import Mathlib

/-!
# 测试：√2 是无理数

用来确认 Lean + Mathlib 安装正常。
* `sqrt_two_irrational_mathlib`：直接引用 Mathlib 已有的定理。
* `sq_ne_two_mul_sq` + `sqrt_two_irrational`：自己从头证明（无限降下法）。
-/

namespace CollatzTest

/-- 直接用 Mathlib 里的定理。 -/
theorem sqrt_two_irrational_mathlib : Irrational (Real.sqrt 2) :=
  irrational_sqrt_two

/-- 核心引理（无限降下法）：不存在自然数 p 和正整数 q 使 p² = 2q²。
若 p² = 2q²，则 p 为偶数，p = 2r，于是 q² = 2r²，且 q < p，无限下降。 -/
theorem sq_ne_two_mul_sq : ∀ p q : ℕ, 0 < q → p ^ 2 ≠ 2 * q ^ 2 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro q hq h
    -- p² 是偶数，所以 p 是偶数
    have h2 : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q ^ 2, h⟩
    obtain ⟨r, rfl⟩ := h2
    -- (2r)² = 2q²  ⇒  q² = 2r²
    have hq' : q ^ 2 = 2 * r ^ 2 := by nlinarith
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        simp at hq'
        omega
      · exact h0
    -- q < 2r，可以用归纳假设
    have hlt : q < 2 * r := by nlinarith
    exact ih q hlt r hr hq'

/-- 自己证明的版本：√2 不是有理数。 -/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := by
  rintro ⟨q, hq⟩
  -- q² = 2
  have h2 : (q : ℝ) ^ 2 = 2 := by
    rw [hq]
    exact Real.sq_sqrt (by norm_num)
  have h3 : q ^ 2 = 2 := by exact_mod_cast h2
  -- 写成 q = num / den，得到 num² = 2·den²
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have h4 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hq2 := Rat.num_div_den q
    rw [← hq2] at h3
    field_simp at h3
    linarith
  have h5 : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast h4
  have h6 : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have := congrArg Int.natAbs h5
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  exact sq_ne_two_mul_sq _ _ q.pos h6

end CollatzTest
