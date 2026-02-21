```
with Dojo(thm, self.timeout, additional_imports=imps) as (

dojo,

init_state,

):

self.dojo = dojo

self.root = InternalNode(

state=init_state,

cumulative_logprob=0.0,

)

self.nodes = {init_state: self.root}

  

try:

asyncio.run(self._best_first_search())

except DojoCrashError as ex:

logger.warning(f"Dojo crashed with {ex} when proving {thm}")

pass

  

if self.root.status == Status.PROVED:

proof = [e.tactic for e in self.root.extract_proof()]

else:

proof = None

  

result = SearchResult(

theorem=thm,

status=self.root.status,

proof=proof,

actor_time=self.actor_time,

environment_time=self.environment_time,

total_time=self.total_time,

num_total_nodes=len(self.nodes),

num_searched_nodes=self.num_expansions,

)

logger.info(result)

return result

  

except DojoInitError as ex:

logger.warning(ex)

return None

  

async def _best_first_search(self) -> None:

time_start = time.monotonic()

  

priority_queue = asyncio.PriorityQueue()

priority_queue.put_nowait((-self.root.priority, self.root))

  

while True:

if priority_queue.empty():

logger.info("Ran out of nodes to search.")

break

  

try:

await self._step(priority_queue)

except DojoTacticTimeoutError:

logger.info(time.monotonic())

logger.info(time_start)

logger.info(time.monotonic() - time_start)

logger.info(self.timeout)

assert time.monotonic() - time_start + tolerance >= self.timeout

  

self.total_time = time.monotonic() - time_start + tolerance

if self.total_time > self.timeout or (

self.max_expansions is not None

and self.num_expansions > self.max_expansions

):

if self.root.status == Status.PROVED:

logger.info("Found a proof!")

self.root.status = Status.OPEN

logger.info("Hit the resource limit (timeout or max_expansions).")

break

  

if self.root.status == Status.FAILED:

logger.info("Failed early!")

break

  

if self.root.status == Status.PROVED:

logger.info("Found a proof!")

break

  

async def _step(self, priority_queue):

"""

Perform a single step of search.

  

Selects the node with the highest priority, queries the model for suggested

tactics, and tries each tactic in the environment, creating and enqueuing

a new node for each valid result.

"""

# Search the node with highest priority.

try:

_, search_node = priority_queue.get_nowait()

except asyncio.QueueEmpty:

return

logger.debug(f"Expanding node: {search_node}")

  

if isinstance(search_node.state, TacticState):

ts = search_node.state.pp

else:

ts = search_node.state.unsolved_tactic_state

suggestions = await self._generate_tactics(ts)

  

# Try all tactics in order of descending logprob, and collect the results. Any

# new nodes are added to `self.nodes`, and edges are added to the result node.

results = []

for tactic, logprob in suggestions:

edge, finished = self._run_tactic(

search_node, tactic, logprob, priority_queue

)

results.append(edge)

if finished:

break

  

# Store the fixed out edges of this node, marking it as explored.

# This will trigger recursively recomputing tree statistics.

search_node.out_edges = results

self.num_expansions += 1

priority_queue.task_done()

  

# If we're running in debug mode, run a full test suite each step

if self.debug:

assert self.num_expansions == sum(

node.is_explored

for node in self.nodes.values()

if isinstance(node, InternalNode)

)

self.check_invariants()

  

@torch.no_grad()

async def _generate_tactics(self, ts: str) -> List[Tuple[str, float]]:

t0 = time.monotonic()

  

path = str(self.theorem.file_path)

  

if self.theorem.repo != self.repo:

path = self.theorem.repo.get_packages_dir() / self.theorem.repo.name / path

  

suggestions = self.tac_gen.generate(

state=ts,

file_path=path,

theorem_full_name=self.theorem.full_name,

theorem_pos=self.position,

num_samples=self.num_sampled_tactics,

)

  

self.actor_time += time.monotonic() - t0

  

logger.debug(f"Tactic suggestions: {suggestions}")

return suggestions

  

def _run_tactic(

self, node: InternalNode, tactic: str, logprob: float, priority_queue

) -> Tuple[Edge, bool]:

t0 = time.monotonic()

response = self.dojo.run_tac(node.state, tactic)
```
dojo 的完整接口，接受：
|接口|说明|
|---|---|
|`__init__(thm, timeout, additional_imports)`|接受定理对象、超时秒数、额外 import 列表|
|`__enter__` → `(dojo, init_state)`|作为上下文管理器，返回 dojo 实例和初始 TacticState|
|`run_tac(state, tactic)` → Response|核心交互方法，返回 5 种响应之一（见下）|****

```
ProofFinished  → 证明完成  → ProofFinishedNode（终止，成功）
LeanError      → Lean 报错 → ErrorNode（终止，失败）
TimeoutError   → 超时      → ErrorNode（终止，失败）
ProofGivenUp   → 放弃      → ErrorNode（终止，失败）
TacticState    → 新状态    → InternalNode（继续搜索）
```
实现与 lean 的交互。注意原版交互基于 lean3，现在在 agent 里面的交互是pantograph.Server，新接口。
## 1) 证明被抽象成什么问题？

对 Lean 来说，一个证明过程就是：

- 当前有一个 **TacticState**（一堆 goals/上下文）
    
- 你输入一个 **tactic 字符串**
    
- Lean 执行后返回：
    
    - 新的 **TacticState**（还没证完），或
        
    - **ProofFinished**（证完了），或
        
    - **LeanError / Timeout / ProofGivenUp**（失败）
        

所以证明搜索就是：在一个状态空间里找一条 tactic 序列，把初始状态推到 ProofFinished。

## 2) 核心三件套：Dojo + 搜索树 + tactic generator

### A. Dojo（环境 / 真实执行器）

`with Dojo(thm, timeout, ...) as (dojo, init_state):`

- 初始化 Lean 环境，把定理扔进去，拿到初始 `init_state`
    
- 后面每次 `_run_tactic` 都是 `dojo.run_tac(state, tactic)` 真跑 Lean
    
- 这保证“模型胡说八道”不会污染：跑不通就是 ErrorNode
    

### B. 搜索树节点（search_tree 里定义的）

你没贴 `search_tree.py`，但从用法能推断节点类型：

- `InternalNode(state=..., cumulative_logprob=...)`：可继续扩展的中间状态
    
- `ProofFinishedNode(ProofFinished)`：叶子：证明完成
    
- `ErrorNode(LeanError/Timeout/ProofGivenUp)`：叶子：不可用
    

边是 `Edge(tactic, src, dst)`，表示“从 src 用 tactic 到 dst”。

重点：它不只是“树”，更像 **DAG**：因为同一个 `TacticState` 可能从不同路径到达，它用 `self.nodes[response]` 去 **去重复用**。

### C. tactic generator（提建议的人）

`self.tac_gen.generate(...) -> List[(tactic, logprob)]`

可能是三种：

1. **FixedTacticGenerator**：永远给一个固定 tactic（比如 `aesop` 之类）当 baseline
    
2. **RetrievalAugmentedGenerator**：RAG + 模型生成（你下面的 “Using RAG” 分支）
    
3. **vLLM**：想用 AsyncLLMEngine 做共享推理（你这段里 `VllmGenerator` 被注释了，所以这个分支现在看起来是不完整的）
    

返回的 `logprob` 很关键：它把“模型觉得这步有多靠谱”量化了。

## 3) 真正的搜索流程：BestFirstSearchProver.search()

### 第 0 步：初始化根节点

```
self.root = InternalNode(state=init_state, cumulative_logprob=0.0)
self.nodes = {init_state: self.root}
asyncio.run(self._best_first_search())
```
BFS的搜索过程。
- `root` 是初始状态
    
- `self.nodes` 是 **状态 -> 节点** 的缓存（防止重复扩展同一状态）

## 4) best-first 主循环：_best_first_search()

它用的是 `asyncio.PriorityQueue()`：
priority_queue.put_nowait((-self.root.priority, self.root))
注意放进去的是 `-priority`，因为 Python PriorityQueue 默认“最小优先”，它想要“最大优先”。

循环里每次做：

1. 队列空 -> 搜索空间耗尽 -> stop
    
2. `await self._step(priority_queue)` 扩展一步
    
3. 更新 `self.total_time`
    
4. 检查终止条件：timeout / max_expansions / root proved / root failed
    
### 终止条件很直白

- **root.status == PROVED**：找到证明
    
- **root.status == FAILED**：判定无解（取决于 search_tree 的 backprop 逻辑）
    
- **资源上限**：timeout 或 expansions 太多

## 5) 每一步扩展：_step()

这是“证明推进”最核心的一段。

### Step 1：取当前最值得扩展的节点

```
_, search_node = priority_queue.get_nowait()
```
这就是 best-first 的“best”：你永远扩展 `priority` 最大的那个节点。
priority的计算方式：
def priority(self) -> float:

return self.cumulative_logprob
就是累积对数似然。

### Step 2：把节点状态转成文本喂给模型

```if isinstance(search_node.state, TacticState):
    ts = search_node.state.pp
else:
    ts = search_node.state.unsolved_tactic_state
suggestions = await self._generate_tactics(ts)
```
- `ts` 是 Lean goal 的 pretty-print 文本
    
- 交给 `tac_gen.generate(...)`
- **`tac_gen` 有三种可能的实现(见 model.py)：**

|类|说明|
|---|---|
|`FixedTacticGenerator` ([model.py:603](vscode-webview://11mc60sg8p5nqbqq957k9og7vvn1oaapa6706pblpnml2h5odb5e/lean_dojo_v2/lean_agent/generator/model.py#L603))|固定策略，不用模型，直接返回预设的 tactic|
|`RetrievalAugmentedGenerator` ([model.py:97](vscode-webview://11mc60sg8p5nqbqq957k9og7vvn1oaapa6706pblpnml2h5odb5e/lean_dojo_v2/lean_agent/generator/model.py#L97))|RAG 模型，用检索增强生成|
|`VllmGenerator` ([model.py:487](vscode-webview://11mc60sg8p5nqbqq957k9og7vvn1oaapa6706pblpnml2h5odb5e/lean_dojo_v2/lean_agent/generator/model.py#L487))|用 vLLM 推理（目前被注释掉了）|

**关于 `generate(state=ts, ...)` 中的 `ts`：**

`ts` 是当前证明的 **tactic state**（目标状态字符串），即 Lean 4 中当前未完成的 goal，类似：

```
⊢ ∀ n : ℕ, n + 0 = n
```

它作为 `state` 参数传给 `generate`，模型以这个 state 为输入，生成若干 tactic 候选（`List[Tuple[str, float]]`，即 tactic + 得分）。

所以是：**以 tactic state 作为提示词，让模型/生成器预测下一步的 tactic**，而不是纯文本对话交互。
### Step 3：按 logprob 从高到低尝试 tactics

```for tactic, logprob in suggestions:
    edge, finished = self._run_tactic(...)
    results.append(edge)
    if finished:
        break
```
很关键：它不是一次只试一个 tactic，而是把 top-K 都试了（`num_sampled_tactics`,实际上是束搜索），并且一旦遇到 `ProofFinished` 就停止继续试更差的建议（节省环境时间）。
### Step 4：把“扩展结果”固定到节点上

```
search_node.out_edges = results  
self.num_expansions += 1  
priority_queue.task_done()
```

这里有一句注释很重要：

> “This will trigger recursively recomputing tree statistics.”

也就是说：`out_edges` 一旦被赋值，这个节点就变成 explored，然后 **搜索树会回溯更新**（priority / status / 价值估计之类）。这部分逻辑都在 `search_tree` 里。

## 6) 运行 tactic：_run_tactic()

它就是“世界模拟器”：
```
response = self.dojo.run_tac(node.state, tactic)
```
然后把 response 分类成三种 node：

- `ProofFinished` -> `ProofFinishedNode`
    
- `LeanError/TimeoutError/ProofGivenUp` -> `ErrorNode`
    
- `TacticState` -> 新的 `InternalNode`
新 InternalNode 的关键属性：
```
cumulative_logprob = logprob + node.cumulative_logprob
```
这意味着它在搜索的是：

> **让整条 tactic 序列的“模型概率乘积最大”（logprob 和最大）**

这非常像一种“概率版 best-first / beam-ish search”：优先扩展模型最确信的一条证明路径。

并且它天然偏爱短证明：因为 logprob 是累加的，步数越多一般总和越小（除非每步都极高概率）。

### 去重：同状态不重复扩展
```
try:  
    result_node = self.nodes[response]  
except KeyError:  
    ... create new node ...
```

这点在定理证明里特别重要，因为 rewrite/normalize 很容易把你绕回同一个状态，不去重就会爆炸。
### 入队：只把 OPEN 的内部节点放回队列

if result_node.status == Status.OPEN:  
    priority_queue.put_nowait((-result_node.priority, result_node))

证明完/失败的节点不再扩展。

---

## 7) 最后怎么拿到 proof？

在 `search()` 结束后：

if self.root.status == Status.PROVED:  
    proof = [e.tactic for e in self.root.extract_proof()]

也就是 `extract_proof()` 会从 root 里沿着某条边链（大概率是“最佳/成功路径”）抽出 tactic 序列。

---

## 8) 分布式那部分：DistributedProver 到底并行了什么？

这一段很多人会误会：它并不是把“单个定理的搜索树”分到多个 worker 并行扩展。

它做的是：**多个定理并行**。

- `ProverActor`：每个 actor 里面跑一个 `BestFirstSearchProver`
    
- `ActorPool.map_unordered(...)`：把 theorem 列表分发给 worker 并行 `search`
    

所以并行粒度是 **theorem-level**，不是 **node expansion-level**。

vLLM 那个 `VllmActor` 的注释写着“shared by all ProverActor”，理念上是：所有 worker 共用一个推理引擎，避免每个 worker 各自加载大模型。但你贴的版本里 `VllmGenerator` 被注释掉了，所以这条线现在看起来还没接通。

---

## 9) 一句话总结它“怎么证明”的内在逻辑

1. 用 Dojo 拿到初始 goal 状态（root）
    
2. 用一个优先队列维护“最值得继续尝试”的中间状态（InternalNode）
    
3. 每次取 priority 最高的状态
    
4. 调 tactic generator 产生 top-K tactic（带 logprob）
    
5. 在 Lean 里逐个执行 tactic，得到新状态/完成/失败
    
6. 新状态入队（去重后），并回溯更新整棵搜索结构的统计量
    
7. root 一旦被回溯判定 PROVED，就抽取一条 tactic 序列返回
    


这是两个层次的问题，需要分开理解：

---

## 累积得分的计算

在 [proof_search.py:298](vscode-webview://11mc60sg8p5nqbqq957k9og7vvn1oaapa6706pblpnml2h5odb5e/lean_dojo_v2/lean_agent/prover/proof_search.py#L298)：

```python
cumulative_logprob=logprob + node.cumulative_logprob
```

以及 [search_tree.py:178](vscode-webview://11mc60sg8p5nqbqq957k9og7vvn1oaapa6706pblpnml2h5odb5e/lean_dojo_v2/lean_agent/prover/search_tree.py#L178)：

```python
@property
def priority(self) -> float:
    return self.cumulative_logprob
```

**累积得分 = 从 root 到当前节点路径上所有 tactic 的 logprob 之和**，这是 best-first search 的优先级。也就是说，路径越好（每步概率越高），总分越高，越优先被展开。

---

## 模型预测时的上下文

但关键问题在于：每步的 `logprob` 是怎么算出来的？

在 [proof_search.py:219-222](vscode-webview://11mc60sg8p5nqbqq957k9og7vvn1oaapa6706pblpnml2h5odb5e/lean_dojo_v2/lean_agent/prover/proof_search.py#L219):

```python
if isinstance(search_node.state, TacticState):
    ts = search_node.state.pp  # ← 只取当前节点的 goal state
...
suggestions = await self._generate_tactics(ts)
```

传给模型的 `state` 只是**当前节点的 tactic state**（即当前还未证明的 goal），不包含之前走过的 tactic 序列。

在 [model.py:427-455](vscode-webview://11mc60sg8p5nqbqq957k9og7vvn1oaapa6706pblpnml2h5odb5e/lean_dojo_v2/lean_agent/generator/model.py#L427)，T5 模型的输入就是这个单独的 state 字符串，做 beam search 生成 tactic。

---

## 总结

|层次|是否包含历史|
|---|---|
|**模型预测**（`generate` 的输入）|只看当前 goal state，**不包含**前面证明序列|
|**累积得分**（`cumulative_logprob`）|把每步的 logprob **累加**，反映整条路径的总质量|

换句话说：模型是 **无记忆的** (Markov)，每步只看当前 goal；但 search 层面通过累积 logprob 保留了路径信息，用来做全局的优先级比较
![[Pasted image 20260221193909.png]]
取对数即得。
