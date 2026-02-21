
- with 字段
e.g. def zeroX (p: Point ): Point  := 
		{p with x := 0}
-  覆盖结构的构造器名称
开头用两个冒号编写：
structure Point where 
	point :: 
	x : Float 
	y:  Float
- #eval origin.x（访问器） 和 #eval Point.x origin(构造器访问风格)
- ![[Pasted image 20260205000725.png]]
- 和类型：允许选择的类型
- 递归数据类型：允许调用自身的类型
- 归纳数据类型：递归和类型。

nat 的定义：模式匹配，如果是 0 则可以，递归定义
链表：递归式调用
隐式参数调用：用{}定义参数列表，自动推断
偶对： def fives : [String](https://lean-lang.org/doc/reference/4.23.0/Basic-Types/Strings/#String___mk "Documentation for String in Lean Language Reference") × [Int](https://lean-lang.org/doc/reference/4.23.0/Basic-Types/Integers/#Int___ofNat "Documentation for Int in Lean Language Reference") := ("five", 5)

语 **多态性（Polymorphism）** 通常指接受类型作为参数的数据类型和定义。
def replaceX (α : Type) (point : PPoint α) (newX : α) : PPoint α := { point with x := newX }
允许修改


SUM 和类型：
inductive Sum (α : Type) (β : Type) : Type where
| inl : α → Sum α β
| inr : β → Sum α β
左注入和右注入

Unit：缺失类型的类型


√![[Pasted image 20260209005841.png]]



#check fun (x : Nat) => x + 5-- λ 和 fun 意思相同
#check λ (x : Nat) => x + 5

fun和 lambda 是关键字，用于定义函数

def double : Nat → Nat :=
  fun x => x + x

#eval double 3
用匿名函数给命名函数赋值，类似 scala


let 关键字引入局部定义，例如：let y := 2 + 2; y * y，将后面的表达式带入前面的结果

函数必须要在 apply 之前，内部就必须要知道类型是正确的，不能运用完函数再进行类型推测。

用 variable 将声明变得紧凑。
variable (α β γ : Type)

def compose (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)

def doTwice (h : α → α) (x : α) : α :=
  h (h x)

def doThrice (h : α → α) (x : α) : α :=
  h (h (h x))
用 section 控制变量的生存周期
namespace：类似 c++的，java 的 package 和 python 的 module

隐参数：用_表示，让lean 自动推断类型，例如 lst 前面的类型声明。
用花括号定义可以直接不输入指定类型。

命题即类型


肯定前件式规则：
def Implies (p q : Prop) : Prop := p → q
structure Proof (p : Prop) : Type where
  proof : p
def Implies (p q : Prop) : Prop := p → q
structure Proof (p : Prop) : Type where
  proof : p
axiom modus_ponens (p q : Prop) :
  Proof (Implies p q) → Proof p →
  Proof q

t:p是证明 p 的断言，即 p 正确，
p->q是 p 推出 q

![[Pasted image 20260209114552.png]]


爆炸原理：
example (hp : p) (hnp : ¬p) : q := [False.elim](https://lean-lang.org/doc/reference/4.26.0/Basic-Propositions/Truth/#False___elim "Documentation for False.elim in Lean Language Reference") (hnp hp)


variable (p q : Prop)

example (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  have hq : q := h.right
  show q ∧ p from And.intro hq hp
have 可以理解成引理

variable (p q : Prop)

example (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  suffices hq : q from And.intro hq hp
  show q from And.right h

suffices 可以理解成只需证的意思


排中律：
open Classical

variable (p : Prop)

#check em p

意味着构造出了一个成立的情况。

推论：双重否定消去原理：
open Classical

theorem dne {p : Prop} (h : ¬¬p) : p :=
  Or.elim (em p)
    (fun hp : p => hp)
    (fun hnp : ¬p => absurd hnp h)
这个就是直接推论，双重否定表示反证法

全称量词 `∀ x : α, p x` 表示，对于每一个 `x : α`，`p x` 成立。与命题连接词一样，在自然演绎系统中，「forall」有引入和消去规则。非正式地，引入规则是：

> 在 `x : α` 是任意的情况下，给定 `p x` 的证明，就可以得到 `∀ x : α, p x` 的证明。

消去规则是：

> 给定 `∀ x : α, p x` 的证明和任何项 `t : α`，就可以得到 `p t` 的证明。


用相等证明定理：
variable (α β : Type)
variable (α β : Type)
example (f : α → β) (a : α) : (fun x => f x) a = f a := rfl
example (a : α) (b : β) : (a, b).1 = a := rfl
example : 2 + 3 = 5 := rfl



example (α : Type) (a b : α) (p : α → Prop)
        (h1 : a = b) (h2 : p a) : p b :=
  Eq.subst h1 h2

example (α : Type) (a b : α) (p : α → Prop)
    (h1 : a = b) (h2 : p a) : p b :=
  h1 ▸ h2

 之上的宏，你可以通过输入 `\t` 来输入它。


计算证明的格式：
![[Pasted image 20260209134322.png]]
自动对齐的形式：
![[Pasted image 20260209134357.png]]
时间复杂度是完全一样的，因为 calc 有接力性质。
def divides (x y : Nat) : Prop :=
  ∃ k, k*x = y

def divides_trans (h₁ : divides x y) (h₂ : divides y z) : divides x z :=
  let ⟨k₁, d₁⟩ := h₁
  let ⟨k₂, d₂⟩ := h₂
  ⟨k₁ * k₂, by rw [Nat.mul_comm k₁ k₂, Nat.mul_assoc, d₁, d₂]⟩

def divides_mul (x : Nat) (k : Nat) : divides x (k*x) :=
  ⟨k, rfl⟩

instance : Trans divides divides divides where
  trans := divides_trans

example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) :=
  calc
    divides x y     := h₁
    _ = z           := h₂
    divides _ (2*z) := divides_mul ..

infix:50 " | " => divides

example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) :=
  calc
    x | y   := h₁
    _ = z   := h₂
    _ | 2*z := divides_mul ..

可以引入 Trans 实例教会 calc 用整除来进行连等式证明。


rw 和 simp 的区别在于，rw 需要注意顺序，simp 不需要

[Exists.intro](https://lean-lang.org/doc/reference/4.26.0/Basic-Propositions/Quantifiers/#Exists___intro "Documentation for Exists.intro in Lean Language Reference") 1 h：用来证明存在性命题。（x，p（x））
匿名构造器记法<x,p(x)>


variable (α : Type) (p q : α → Prop)

example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  Exists.elim h
    (fun w =>
     fun hw : p w ∧ q w =>
     show ∃ x, q x ∧ p x from ⟨w, hw.right, hw.left⟩)

把存在性的实例找出来，并且用存在的三元组实例化存在的实例。

variable (α : Type) (p q : α → Prop)

example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  match h with
  | ⟨w, hw⟩ => ⟨w, hw.right, hw.left⟩

用 match 直接消去存在性量词。

notation "‹" p "›" => show p by assumption
编写 p 要求 lean 填充证明




### 策略

theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p :=
  by apply And.intro
     exact hp
     apply And.intro
     exact hq
     exact hp

by <tactics>

接受符合表达式形式：

theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro hp
  exact And.intro hq hp


example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    apply Or.elim (And.right h)
    . intro hq
      apply Or.inl
      apply And.intro
      . exact And.left h
      . exact hq
    . intro hr
      apply Or.inr
      apply And.intro
      . exact And.left h
      . exact hr
  . intro h
    apply Or.elim h
    . intro hpq
      apply And.intro
      . exact And.left hpq
      . apply Or.inl
        exact And.right hpq
    . intro hpr
      apply And.intro
      . exact And.left hpr
      . apply Or.inr
        exact And.right hpr

intro 和 apply 结合形成对命题的操作（合取和析取）
策略：
**apply** ：构造
** intro ** : 假设
** exact  ** ：跟随 apply，后面加被构造的对象
** assumption ** 查看当前的假设，一旦匹配上就会使用假设
example (p q : α → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro ⟨w, hpw, hqw⟩
  exact ⟨w, hqw, hpw⟩

intro 策略允许直接隐式 match。

variable (x y z w : Nat)

example (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w := by
  apply Eq.trans h₁
  apply Eq.trans h₂
  assumption   -- applied h₃

example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intros
  apply Eq.trans
  apply Eq.symm
  assumption
  assumption

这里的区别在于，命题的形式不一样，用 intros 拆箱后，仍然可以匹配上所有的 assumption。

注意 intros 后的所有假设不可访问，除非挂上 un，或者直接 intros 后就自己起名：
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intro a b c h1 h2 -- 手动给变量和假设起名
  apply Eq.trans
  apply Eq.symm
  exact h2 -- 现在 h2 是你亲手起的名，它是“健康的”且可访问的
  exact h1

或者接着重命名：
example : ∀ a b c d : Nat, a = b → a = d → a = c → c = b := by
  intros
  rename_i h1 _ h2
  apply Eq.trans
  apply Eq.symm
  exact h2
  exact h1

### rfl 策略是用来操作自反目标
根据定义，显然。

repeat：多次组合多个策略：
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intros
  apply Eq.trans
  apply Eq.symm
  repeat assumption

可以省略组合策略的次数，直到定理获证。

** revert **，索引的是目标而不是假设：
![[Pasted image 20260209201858.png]]



revert 配合 intros：提取目标所需的假设
但是 `[revert](https://lean-lang.org/doc/reference/4.26.0/Tactic-Proofs/The-Tactic-Language/#revert "Documentation for tactic in Lean Language Reference")` 更聪明，因为它不仅会还原上下文中的一个元素，还会还原上下文中所有依赖它的后续元素。 例如，在上面的例子中，还原 `x` 会带来 `h`。

你只能 `[revert](https://lean-lang.org/doc/reference/4.26.0/Tactic-Proofs/The-Tactic-Language/#revert "Documentation for tactic in Lean Language Reference")` 局部环境中的一个元素，也就是一个局部变量或假设。 但是你可以使用 `[generalize](https://lean-lang.org/doc/reference/4.26.0/Tactic-Proofs/Tactic-Reference/#generalize "Documentation for tactic in Lean Language Reference")` 策略将目标中的任意表达式替换为新的变量：


** generalize **将具体数字变成任意的变量，扩展命题（通常用于数学归纳法）

example : 2 + 3 = 5 := by
  generalize h : 3 = x
  rw [← h]

标签，让他变成赋值过程作为引理。
用 cases 分解析取式：
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => apply Or.inr; exact hp
  | inr hq => apply Or.inl; exact hq


用 case 分解合取：
example (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  cases h with
  | intro hp hq => constructor; exact hq; exact hp

这里只能够出现一个策略。

**constructor** 用于将目标拆解成两个目标（后面接 apply 分解），便于前面case 匹配，分别证明两个目标

contradition 策略搜索当前目标的假设中的矛盾。
match 策略：
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    match h with
    | ⟨_, Or.inl _⟩ =>
      apply Or.inl; constructor <;> assumption
    | ⟨_, Or.inr _⟩ =>
      apply Or.inr; constructor <;> assumption
  . intro h
    match h with
    | Or.inl ⟨hp, hq⟩ =>
      constructor; exact hp; apply Or.inl; exact hq
    | Or.inr ⟨hp, hr⟩ =>
      constructor; exact hp; apply Or.inr; exact hr

用关键字 at 去简化假设