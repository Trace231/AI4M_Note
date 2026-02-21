### 二、双编码器（Bi-encoder）评分机制

#### 架构：T5 Encoder-only，共享权重，两路编码

```
query (Context)  ──→  T5 Encoder ──→  masked_mean_pool ──→  L2_norm ──→  e_q ∈ ℝ^d
premise (text)   ──→  T5 Encoder ──→  masked_mean_pool ──→  L2_norm ──→  e_p ∈ ℝ^d
```

**关键**：query 和 premise **共享同一个** T5 Encoder（对比 Cross-encoder 是拼接输入）。

#### `_encode` 的三步实现（[model.py:171](vscode-webview://11mc60sg8p5nqbqq957k9og7vvn1oaapa6706pblpnml2h5odb5e/lean_dojo_v2/lean_agent/retrieval/model.py#L171)）

```python
# 1. T5 前向传播
hidden_states = self.encoder(input_ids, attention_mask).last_hidden_state  # [B, L, d]

# 2. 掩码平均池化（忽略 padding token）
lens = attention_mask.sum(dim=1)                                            # [B]
features = (hidden_states * attention_mask.unsqueeze(2)).sum(dim=1) / lens.unsqueeze(1)  # [B, d]

# 3. L2 归一化 → 单位球面上的向量
return F.normalize(features, dim=1)                                         # ||e|| = 1
```

#### 评分公式（[model.py:216](vscode-webview://11mc60sg8p5nqbqq957k9og7vvn1oaapa6706pblpnml2h5odb5e/lean_dojo_v2/lean_agent/retrieval/model.py#L216)）

```python
# 单位向量的余弦相似度 = 内积
similarity = torch.mm(context_emb, all_premise_embs.t())   # [B_q, B_p]，值域 [-1, 1]
```

**为什么用内积而不是完整的余弦公式**：因为 `_encode` 末尾已经 L2 归一化，内积即余弦相似度，计算更高效。