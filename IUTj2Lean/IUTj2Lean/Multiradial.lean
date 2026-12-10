import Mathlib

/-!
# 望月的简化模型 (Smm)、争议的核心系数 c，以及 LVEx

## (Smm)：望月 Rpt2018 开头的玩具模型

A、B > 0，链接给出 −2B = −A，“定理 3.11” 给出 −2B ≤ −2A + 1，于是 A ≤ 1。
望月说 SS 的错误相当于令 A = B，从而 A = B = 0，产生矛盾。

这里把 “2” 换成一般的 W（平均 j²），并把 “定理 3.11” 右端的系数写成 c：

* 链接：      −W · B = −A
* 定理 3.11： −W · B ≤ −c · A + ε    （ε 是不确定性带来的误差）

`general_bound` 证明：这两条合起来恰好等价于 (c − 1) · A ≤ ε。
所以：

* c = W（望月：多径表示在 q 侧仍然看得到 j²）→ (W − 1) · A ≤ ε，非平凡的界；
* c = 1（SS：用两边共有的数据算，j² 必然丢失）→ 0 ≤ ε，空话。

整个证明押在 c 是 W 还是 1 上。

## 共有数据定理

`shared_forces_c_eq_one`：若定理 3.11 右端只依赖链接两边共有的数据，
而在 q 侧用标准归一化去读这份数据得到的是 A（望月 (C12) 也承认这一点），
那么 c 只能是 1。望月的回应等于说：右端还依赖另外的数据
（étale theta 函数和标签 j），这些数据经 Kummer 理论在 q 侧落地时给出 c = W。
这一步（并扛过 Ind1–Ind3）就是至今没有显式写出来的计算，
这里只能把它写成假设 `MochizukiClaim`。

## LVEx：望月 Rpt2018 §12 的例子

R ⊆ S，μlog(S) = log(4a + 4b) > μlog(R) = log(4a + 2b)。
它说明 “带不确定性的非线性估计可以和线性粘合相容”，
但相容性依赖于 λ 的选取（`lvex_needs_lambda`），并不自动成立。
-/

noncomputable section

namespace IUTj2

/-! ## (Smm) 与系数 c -/

/-- 望月原版 (Smm)：−2B = −A，−2B ≤ −2A + 1 ⇒ A ≤ 1。 -/
theorem smm (A B : ℝ) (hlink : -(2 * B) = -A) (hthm : -(2 * B) ≤ -(2 * A) + 1) :
    A ≤ 1 := by
  linarith

/-- 望月说的 SS 错误：若 A = B，链接迫使 A = 0，与 A > 0 矛盾。 -/
theorem smm_identify (A B : ℝ) (hA : 0 < A) (hlink : -(2 * B) = -A) (hAB : A = B) :
    False := by
  subst hAB
  linarith

/-- 链接本身对 A 没有任何约束：任何 A 都有对应的 B。
所以 (Smm) 里的全部内容都在“定理”那一行。 -/
theorem smm_link_alone (A : ℝ) : ∃ B : ℝ, -(2 * B) = -A :=
  ⟨A / 2, by ring⟩

/-- 在链接成立的前提下，“定理 3.11” 与结论 A ≤ 1 等价。
也就是说，这个玩具模型里定理 3.11 承担了全部内容，不能拿结论去证它。 -/
theorem smm_thm_iff (A B : ℝ) (hlink : -(2 * B) = -A) :
    -(2 * B) ≤ -(2 * A) + 1 ↔ A ≤ 1 := by
  constructor <;> intro h <;> linarith

/-- 一般形式：链接 −W·B = −A 之下，“定理 3.11” −W·B ≤ −c·A + ε
等价于 c·A − A ≤ ε，即 (c − 1)·A ≤ ε。 -/
theorem general_bound (W c A B ε : ℝ) (hlink : -(W * B) = -A) :
    -(W * B) ≤ -(c * A) + ε ↔ c * A - A ≤ ε := by
  constructor <;> intro h <;> linarith

/-- c = W > 1（望月的读法）：得到 A ≤ ε/(W − 1) 形式的非平凡上界。 -/
theorem bound_if_c_eq_W (W A B ε : ℝ)
    (hlink : -(W * B) = -A) (hthm : -(W * B) ≤ -(W * A) + ε) :
    (W - 1) * A ≤ ε := by
  have h := (general_bound W W A B ε hlink).mp hthm
  linarith

/-- c = 1（SS 的读法）：“定理 3.11” 退化为 0 ≤ ε，对 A 毫无约束。 -/
theorem trivial_if_c_eq_one (W A B ε : ℝ) (hlink : -(W * B) = -A) :
    -(W * B) ≤ -(1 * A) + ε ↔ 0 ≤ ε := by
  constructor <;> intro h <;> linarith

/-! ## 共有数据定理 -/

/-- 设 `S` 是链接两边共有的数据，`shareΘ`、`shareQ` 分别是从两边提取共有数据的方式，
链接说两者相同。`rhs : S → ℝ` 是“定理 3.11 右端（除去误差）”，只依赖共有数据。
若在 q 侧读出的是 −A，且 Θ 侧读出的被声称是 −c·A，那么 c·A = A；
A ≠ 0 时 c = 1。 -/
theorem shared_forces_c_eq_one {S ThetaSide QSide : Type*}
    (shareΘ : ThetaSide → S) (shareQ : QSide → S) (θ : ThetaSide) (q : QSide)
    (hlink : shareΘ θ = shareQ q)
    (rhs : S → ℝ) (A c : ℝ) (hA : A ≠ 0)
    (hq : rhs (shareQ q) = -A) (hθ : rhs (shareΘ θ) = -(c * A)) :
    c = 1 := by
  rw [hlink, hq] at hθ
  have h : (c - 1) * A = 0 := by linarith
  rcases mul_eq_zero.mp h with h1 | h1
  · linarith
  · exact absurd h1 hA

/-- 望月的主张，写成一个待证的命题：存在一个读出方式 `rhs`，
它除了共有数据之外还依赖额外数据 `extra`（étale theta 函数、标签 j 等），
在 q 侧读出 Θ-pilot 时给出 −W·A（误差不超过 ε），即 c = W。
这正是 IUT III 推论 3.12 证明 Step (xi) 需要、但没有被显式计算的那一步。
本项目不证明它，只把它摆在这里。 -/
def MochizukiClaim {S E : Type*} (W A ε : ℝ) (shared : S) (extra : E)
    (rhs : S → E → ℝ) : Prop :=
  rhs shared extra ≤ -(W * A) + ε

/-- 一旦接受 `MochizukiClaim`（并且 Θ-pilot 的对数体积 −W·B 不超过这个读出值），
结论就是非平凡的 (W − 1)·A ≤ ε。所有分量都在这个假设里。 -/
theorem bound_from_claim {S E : Type*} (W A B ε : ℝ) (shared : S) (extra : E)
    (rhs : S → E → ℝ)
    (hlink : -(W * B) = -A)
    (hrep : -(W * B) ≤ rhs shared extra)
    (hclaim : MochizukiClaim W A ε shared extra rhs) :
    (W - 1) * A ≤ ε := by
  unfold MochizukiClaim at hclaim
  linarith

/-! ## LVEx -/

/-- LVEx 中两个区域的面积：R 的面积是 4a + 2b，对称化后的 S 是 4a + 4b。
对数体积严格增大。 -/
theorem lvex_strict (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (4 * a + 2 * b) < Real.log (4 * a + 4 * b) :=
  Real.log_lt_log (by linarith) (by linarith)

/-- 望月要求 μlog(S) > 0 > λ > μlog(R)。此时粘合因子 ρ = μlog(R)/λ 大于 1，
对应 Θ-link 是一个“除以 ρ”的线性粘合。 -/
theorem lvex_rho_gt_one (muR lam : ℝ) (hl : lam < 0) (hR : muR < lam) :
    1 < muR / lam :=
  (one_lt_div_of_neg hl).mpr hR

/-- 但这不是自动的：总有 λ 使链条失败。LVEx 只说明相容是可能的，
不说明 IUT 的具体构造落在相容的那一侧。 -/
theorem lvex_needs_lambda (a b : ℝ) :
    ∃ lam : ℝ, ¬ (lam < Real.log (4 * a + 4 * b)) :=
  ⟨Real.log (4 * a + 4 * b), lt_irrefl _⟩

end IUTj2

end
