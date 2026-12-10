import Mathlib

/-!
# 定理 3.11 与 Ind1–Ind3 的局部“层级模型”

**这不是 IUT III 定理 3.11 的真正形式化。** 真正的形式化需要 étale 基本群、
tempered 基本群、Frobenioid、远阿贝尔重建算法、log-link 与 Kummer 理论，
Mathlib 目前都没有；而且争议的那一步本身就要求先把定义精确到双方都认可，
这一点至今没有做到。

这里做的是：只看一个坏约化素数 v，把所有区域都换成它们的“层级”，
把 Ind1–Ind3 写成作用在层级上的具体操作，然后问推论 3.12 需要的那个包含关系
能不能从定理 3.11 推出来。

## 模型

* 一维 k-向量空间里的格 π^n · O 用整数 n（层级）表示，n 越小格越大。
  对数体积（以 log #(O/π) 为单位）为 μlog = −n。
* 乘以赋值为 e 的元素：层级加 e。一维空间的张量积：层级相加。
* 每一列（Hodge 剧场）有自己的 Q = v(q̲) > 0 和 log-shell 的层级 s
  （log-shell 比 O 大时 s < 0；在 IUT IV 里它由差分、判别式控制，对应 d(P) 那一项）。
* 第 j 个 Θ-pilot 的区域：q̲^(j²) · （j 个 log-shell 的张量包），层级 j²Q + j·s。
  （按 SS (1.5) 的近似取 j 个因子。）
* q-pilot 的区域：q̲ · O，层级 Q。

## 三种不确定性

* **Ind1**：重排张量包里的因子（过程/标签的对称）。张量积层级不变。
* **Ind2**：单位群部分的自同构，在 log-shell 上表现为乘以单位，赋值为 0，层级不变。
* **Ind3**：log-Kummer 对应只是“上半相容”：真实区域只知道被包含在表示出来的区域里。

## 结论

* `thm311_local`：Θ-pilot 的多径表示在 Ind1、Ind2 下层级不变，
  全纯包的对数体积是 −(j²Q + j·s)。在这个模型里定理 3.11 可以证明。
* `needed_iff_cor312`、`needed_iff_bound`：推论 3.12 需要的是
  “经 Θ-link 送到第 1 列的对象（第 1 列的 q-pilot）落在这个全纯包里”，
  它恰好等价于 (j² − 1)·Q ≤ j·(−s)，也就是高度上界本身。
* `transports_differ`：同一个 Θ-pilot 有两种送到第 1 列的方式，
  经 Θ-link 得到层级 Q，经多径表示得到层级 j²Q + j·s，一般不相等。
  这就是 SS 交换图里的不交换。
* `needed_fails`：对任意 log-shell 层级 s，都存在一列满足定理 3.11 的全部结构，
  但所需的包含不成立。所以在这个模型里定理 3.11 加 Ind1–Ind3 推不出推论 3.12。
* `ind3OnLink_iff`：望月的读法相当于把 Ind3 也用到经 Θ-link 送来的对象上。
  写成公理后，它恰好等价于所有 j 的高度上界，不是一条独立的原理。

望月会反对的地方：模型把两列都落到同一种“层级”上比较，他会说这相当于
混同了两边的环结构。模型保留了两列各自的 Q、s，但
“多径表示用第 1 列的 q 来 Kummer 落地”和“Θ-link 的像是第 1 列的 q-pilot”
这两个选择是按 SS 和望月 (C16) 的描述做的。
-/

namespace IUTj2.Local

/-! ## 格、体积、张量积 -/

/-- 格 π^n · O，用层级 n 表示。 -/
abbrev Lvl := ℤ

/-- 包含关系：π^a · O ⊆ π^b · O ⇔ b ≤ a。 -/
def Contained (a b : Lvl) : Prop := b ≤ a

/-- 对数体积：μlog(π^n · O) = −n。 -/
def vol (a : Lvl) : ℤ := -a

theorem vol_mono {a b : Lvl} (h : Contained a b) : vol a ≤ vol b := by
  unfold Contained at h
  unfold vol
  linarith

/-- 乘以赋值为 e 的元素。 -/
def scale (e : ℤ) (a : Lvl) : Lvl := a + e

/-- 一维空间里一列格的张量积。 -/
def tensor (l : List Lvl) : Lvl := l.sum

/-! ## 一列（Hodge 剧场）的局部数据 -/

structure Column where
  /-- v(q̲) -/
  Q : ℤ
  /-- log-shell 的层级 -/
  s : ℤ
  hQ : 0 < Q

/-- 第 j 个张量包：j 个 log-shell。 -/
def packet (C : Column) (j : ℕ) : List Lvl := List.replicate j C.s

/-- 第 j 个 Θ-pilot 在本列环结构里的区域：q̲^(j²) · 张量包。 -/
def thetaRegion (C : Column) (j : ℕ) : Lvl :=
  scale ((j : ℤ) ^ 2 * C.Q) (tensor (packet C j))

/-- q-pilot 的区域：q̲ · O。 -/
def qRegion (C : Column) : Lvl := C.Q

theorem thetaRegion_eq (C : Column) (j : ℕ) :
    thetaRegion C j = (j : ℤ) ^ 2 * C.Q + j * C.s := by
  unfold thetaRegion scale tensor packet
  first
    | rw [List.sum_replicate_int]; ring
    | rw [List.sum_replicate, nsmul_eq_mul]; ring

/-! ## Ind1、Ind2 -/

/-- 一个不确定性操作：先重排张量包的因子（Ind1），再把每个因子乘以一个单位（Ind2）。 -/
structure IndOp where
  /-- Ind1：重排 -/
  perm : List Lvl → List Lvl
  perm_spec : ∀ l, (perm l).Perm l
  /-- Ind2：所乘元素的赋值 -/
  unitVal : ℤ
  /-- 单位的赋值为 0 -/
  unit_spec : unitVal = 0

def IndOp.act (g : IndOp) (l : List Lvl) : List Lvl :=
  (g.perm l).map (scale g.unitVal)

/-- Ind1、Ind2 不改变张量包的层级（所以不改变对数体积）。 -/
theorem IndOp.tensor_act (g : IndOp) (l : List Lvl) : tensor (g.act l) = tensor l := by
  unfold IndOp.act tensor scale
  rw [g.unit_spec]
  simp only [add_zero, List.map_id', List.map_id_fun', id_eq, List.map_id]
  exact (g.perm_spec l).sum_eq

/-- 恒等操作。 -/
def idOp : IndOp := ⟨id, fun l => List.Perm.refl l, 0, rfl⟩

/-! ## Ind3 -/

/-- Ind3：真实区域只知道被包含在表示出来的区域里（上半相容）。 -/
def Ind3 (truth rep : Lvl) : Prop := Contained truth rep

/-- 在 Ind3 之下，只能得到对数体积的不等式，不能得到等式。 -/
theorem ind3_vol {truth rep : Lvl} (h : Ind3 truth rep) : vol truth ≤ vol rep :=
  vol_mono h

/-! ## 定理 3.11（局部层级模型） -/

/-- 第 j 个 Θ-pilot 在列 C 中的多径表示：所有 Ind1、Ind2 操作下的像。 -/
def mrRep (C : Column) (j : ℕ) : Set Lvl :=
  {r | ∃ g : IndOp, r = scale ((j : ℤ) ^ 2 * C.Q) (tensor (g.act (packet C j)))}

/-- 多径表示只有一个层级，所以全纯包就是它本身。 -/
theorem mrRep_eq (C : Column) (j : ℕ) : mrRep C j = {thetaRegion C j} := by
  ext r
  constructor
  · rintro ⟨g, rfl⟩
    show scale ((j : ℤ) ^ 2 * C.Q) (tensor (g.act (packet C j))) = thetaRegion C j
    rw [g.tensor_act, thetaRegion]
  · intro h
    rw [Set.mem_singleton_iff] at h
    show ∃ g : IndOp, r = scale ((j : ℤ) ^ 2 * C.Q) (tensor (g.act (packet C j)))
    refine ⟨idOp, ?_⟩
    rw [h, idOp.tensor_act, thetaRegion]

/-- **定理 3.11（局部层级模型）**：Θ-pilot 的多径表示中每个区域的对数体积都是
−(j²Q + j·s)，与 Ind1、Ind2 的选取无关。 -/
theorem thm311_local (C : Column) (j : ℕ) :
    ∀ r ∈ mrRep C j, vol r = -((j : ℤ) ^ 2 * C.Q + j * C.s) := by
  intro r hr
  rw [mrRep_eq, Set.mem_singleton_iff] at hr
  rw [hr, thetaRegion_eq]
  rfl

/-! ## 推论 3.12 需要什么 -/

/-- 经 Θ-link 把第 0 列的 Θ-pilot 送到第 1 列：得到第 1 列的 q-pilot。 -/
def linkTransport (C1 : Column) : Lvl := qRegion C1

/-- 经多径表示把第 0 列的 Θ-pilot 送到第 1 列：用第 1 列的 q 做 Kummer 落地。 -/
def mrTransport (C1 : Column) (j : ℕ) : Lvl := thetaRegion C1 j

/-- 两种送法一般不一致：相等当且仅当 (j² − 1)·Q + j·s = 0。 -/
theorem transports_differ (C1 : Column) (j : ℕ) :
    linkTransport C1 = mrTransport C1 j ↔ ((j : ℤ) ^ 2 - 1) * C1.Q + j * C1.s = 0 := by
  unfold linkTransport mrTransport qRegion
  rw [thetaRegion_eq]
  constructor <;> intro h <;> linarith

/-- 推论 3.12 需要的包含：经 Θ-link 送来的对象落在多径表示的全纯包里（Ind3 的形式）。 -/
def NeededContainment (C1 : Column) (j : ℕ) : Prop :=
  Ind3 (linkTransport C1) (mrTransport C1 j)

/-- 所需包含 ⇔ −|log(q)| ≤ −|log(Θ)|，即推论 3.12 的形状。 -/
theorem needed_iff_cor312 (C1 : Column) (j : ℕ) :
    NeededContainment C1 j ↔ vol (linkTransport C1) ≤ vol (mrTransport C1 j) := by
  unfold NeededContainment Ind3 Contained vol
  constructor <;> intro h <;> linarith

/-- 所需包含 ⇔ (j² − 1)·Q ≤ j·(−s)：高度上界本身。 -/
theorem needed_iff_bound (C1 : Column) (j : ℕ) :
    NeededContainment C1 j ↔ ((j : ℤ) ^ 2 - 1) * C1.Q ≤ j * (-C1.s) := by
  unfold NeededContainment Ind3 Contained linkTransport mrTransport qRegion
  rw [thetaRegion_eq]
  constructor <;> intro h <;> linarith

/-- **定理 3.11 推不出推论 3.12（在本模型中）**：对任意 log-shell 层级 s 和 j ≥ 2，
都有一列满足定理 3.11 的全部结构（`thm311_local` 对每一列都成立），
但所需的包含不成立。 -/
theorem needed_fails (s : ℤ) (j : ℕ) (hj : 2 ≤ j) :
    ∃ C1 : Column, C1.s = s ∧ ¬ NeededContainment C1 j := by
  have hQ : (0 : ℤ) < s * s + 1 := by nlinarith [mul_self_nonneg s]
  refine ⟨⟨s * s + 1, s, hQ⟩, rfl, ?_⟩
  rw [needed_iff_bound]
  show ¬ (((j : ℤ) ^ 2 - 1) * (s * s + 1) ≤ j * (-s))
  push_neg
  have hJ : (2 : ℤ) ≤ j := by exact_mod_cast hj
  have h1 : (0 : ℤ) < s * s + s + 1 := by nlinarith [mul_self_nonneg (2 * s + 1)]
  have h2 : (j : ℤ) ≤ (j : ℤ) ^ 2 - 1 := by nlinarith
  have hA := mul_le_mul_of_nonneg_right h2 hQ.le
  have hB := mul_pos (by linarith : (0 : ℤ) < j) h1
  linarith

/-! ## 望月的读法：把 Ind3 用到经 Θ-link 送来的对象上 -/

/-- 对 j = 1, …, m，经 Θ-link 送来的对象都落在多径表示的全纯包里。 -/
def Ind3OnLink (C1 : Column) (m : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ m → NeededContainment C1 j

/-- 这条“公理”恰好等价于所有 j 的高度上界，本身不是独立的原理。 -/
theorem ind3OnLink_iff (C1 : Column) (m : ℕ) :
    Ind3OnLink C1 m ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ m → ((j : ℤ) ^ 2 - 1) * C1.Q ≤ j * (-C1.s) := by
  unfold Ind3OnLink
  simp only [needed_iff_bound]

/-- 接受这条公理（m ≥ 2）就得到 3Q ≤ 2·(−s)：Q 被 log-shell 的大小控制住。 -/
theorem bound_from_ind3OnLink (C1 : Column) (m : ℕ) (hm : 2 ≤ m)
    (H : Ind3OnLink C1 m) : 3 * C1.Q ≤ 2 * (-C1.s) := by
  have h := (ind3OnLink_iff C1 m).mp H 2 (by norm_num) hm
  norm_num at h
  linarith

end IUTj2.Local
