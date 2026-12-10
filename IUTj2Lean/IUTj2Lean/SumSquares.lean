import Mathlib

/-!
# j² 的平均值

theta 值 Θⱼ = q^(j²)，j = 1, …, ℓ*，其中 ℓ = 2m + 1，ℓ* = m。
本文件证明：

* `six_mul_sum_sq`：6 · Σ_{j=0}^{m} j² = m(m+1)(2m+1)
* `twelve_mul_sum_sq`：12 · Σ j² = m · ℓ · (ℓ+1)（ℓ = 2m+1）
* `avg_sq`：平均值 (1/m) Σ j² = ℓ(ℓ+1)/12
* `avg_sq_ell5`：ℓ = 5（j = 1, 2）时平均值是 5/2

（求和从 j = 0 开始，j = 0 那一项是 0，不影响结果。）
-/

open Finset

namespace IUTj2

theorem six_mul_sum_sq (m : ℕ) :
    6 * ∑ j ∈ range (m + 1), j ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    first | linarith [ih] | nlinarith [ih]

/-- 12 · Σ_{j=1}^{m} j² = m · ℓ · (ℓ + 1)，其中 ℓ = 2m + 1。 -/
theorem twelve_mul_sum_sq (m : ℕ) :
    12 * ∑ j ∈ range (m + 1), j ^ 2 = m * (2 * m + 1) * (2 * m + 2) := by
  have h := six_mul_sum_sq m
  calc 12 * ∑ j ∈ range (m + 1), j ^ 2
      = 2 * (6 * ∑ j ∈ range (m + 1), j ^ 2) := by ring
    _ = 2 * (m * (m + 1) * (2 * m + 1)) := by rw [h]
    _ = m * (2 * m + 1) * (2 * m + 2) := by ring

/-- j² 在 j = 1, …, m 上的平均值等于 ℓ(ℓ+1)/12，其中 ℓ = 2m + 1。 -/
theorem avg_sq (m : ℕ) (hm : 0 < m) :
    (∑ j ∈ range (m + 1), (j : ℝ) ^ 2) / m
      = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) / 12 := by
  have h : (12 : ℝ) * ∑ j ∈ range (m + 1), (j : ℝ) ^ 2
      = (m : ℝ) * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2) := by
    exact_mod_cast twelve_mul_sum_sq m
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [div_eq_iff hm']
  linarith [h]

/-- ℓ = 5：j = 1, 2，平均值 (1 + 4)/2 = 5/2。 -/
theorem avg_sq_ell5 : (∑ j ∈ range 3, (j : ℝ) ^ 2) / 2 = 5 / 2 := by
  norm_num [sum_range_succ]

end IUTj2
