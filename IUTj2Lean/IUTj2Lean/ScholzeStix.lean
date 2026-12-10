import Mathlib

/-!
# Scholze–Stix 公式 (1.4)–(1.6)：保留 j² 和去掉 j² 分别推出什么

记号（与 Scholze–Stix §1.3 对应）：

* `L` = ℓ（素数，ℓ = 2m + 1）
* `d` = d(P)，对数根判别式
* `Q` = deg(q̲) = deg(q_E)/(2ℓ)，即 −|log(q)| = −Q
* `W` = theta 部分权重的平均值：
  保留 j² 时 W = (1/m) Σ j² = ℓ(ℓ+1)/12（见 `SumSquares.avg_sq`）；去掉 j² 时 W = 1

对 j 取平均后，(1.5)/(1.6) 的右端都具有形式

  −|log(Θ)| ≈ (ℓ+1)/4 · d − W · Q

（(1/m) Σ j = (m+1)/2 = (ℓ+1)/4）。推论 3.12 即 (1.4)：−Q ≤ −|log(Θ)|。

本文件只做代数：给定这个近似公式，j² 在不在会导致什么结论。
近似公式本身是否就是 IUT 推出来的东西，正是争议所在，不在这里证明。
-/

noncomputable section

namespace IUTj2

/-- −|log(Θ)| 的近似值：(ℓ+1)/4 · d − W · Q。 -/
def negLogTheta (L d Q W : ℝ) : ℝ := (L + 1) / 4 * d - W * Q

/-- 推论 3.12 / SS (1.4)：−|log(q)| ≤ −|log(Θ)|，其中 −|log(q)| = −Q。 -/
def Cor312 (L d Q W : ℝ) : Prop := -Q ≤ negLogTheta L d Q W

/-- 一般权重：不等式等价于 (W − 1) · Q ≤ (ℓ+1)/4 · d。
所以真正起作用的是 W − 1，即 j² 比 1 多出来的那部分。 -/
theorem cor312_iff (L d Q W : ℝ) :
    Cor312 L d Q W ↔ (W - 1) * Q ≤ (L + 1) / 4 * d := by
  unfold Cor312 negLogTheta
  constructor <;> intro h <;> linarith

/-! ## 保留 j²：W = ℓ(ℓ+1)/12，得到非平凡的界 -/

/-- 保留 j²：Q · (ℓ(ℓ+1) − 12) ≤ 3(ℓ+1) · d。 -/
theorem with_j2 (L d Q : ℝ) (h : Cor312 L d Q (L * (L + 1) / 12)) :
    Q * (L * (L + 1) - 12) ≤ 3 * (L + 1) * d := by
  unfold Cor312 negLogTheta at h
  linarith

/-- 换回 SS 原文的变量 D = deg(q_E) = 2ℓQ：
D · (ℓ(ℓ+1) − 12) ≤ 6ℓ(ℓ+1) · d，即 SS 文中的 D/6 · (1 − 12/(ℓ(ℓ+1))) ≤ d(P)。 -/
theorem with_j2_deg (L d Q : ℝ) (hL : 0 < L) (h : Cor312 L d Q (L * (L + 1) / 12)) :
    (2 * L * Q) * (L * (L + 1) - 12) ≤ 6 * L * (L + 1) * d := by
  have h1 := with_j2 L d Q h
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * L)
  linarith

/-- 保留 j² 时，只要 ℓ ≥ 4，Q 就被 d 控制住：8Q ≤ 3(ℓ+1) · d。
这就是 IUT 想要的 Szpiro 型高度上界的雏形。 -/
theorem with_j2_bound (L d Q : ℝ) (hL : 4 ≤ L) (hQ : 0 ≤ Q)
    (h : Cor312 L d Q (L * (L + 1) / 12)) : 8 * Q ≤ 3 * (L + 1) * d := by
  have h1 := with_j2 L d Q h
  have h8 : (8 : ℝ) ≤ L * (L + 1) - 12 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h8 hQ
  linarith

/-! ## 去掉 j²：W = 1，不等式变成空话（SS (1.6)） -/

/-- 去掉 j²：推论 3.12 等价于 0 ≤ (ℓ+1)/4 · d，里面根本没有 Q。 -/
theorem without_j2_iff (L d Q : ℝ) : Cor312 L d Q 1 ↔ 0 ≤ (L + 1) / 4 * d := by
  unfold Cor312 negLogTheta
  constructor <;> intro h <;> linarith

/-- 去掉 j²：对任意 Q 都成立，是一句永远为真的话。 -/
theorem without_j2_trivial (L d : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d) (Q : ℝ) :
    Cor312 L d Q 1 := by
  rw [without_j2_iff]
  exact mul_nonneg (by linarith) hd

/-- 去掉 j²：推不出 Q 的任何上界。不管 B 多大，都有 Q > B 满足不等式。 -/
theorem without_j2_no_bound (L d : ℝ) (hL : 0 ≤ L) (hd : 0 ≤ d) (B : ℝ) :
    ∃ Q, B < Q ∧ Cor312 L d Q 1 :=
  ⟨B + 1, by linarith, without_j2_trivial L d hL hd (B + 1)⟩

end IUTj2

end
