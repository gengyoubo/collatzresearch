import CollatzLean.Steiner
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# G6.A（Steiner）：用 log₂3 的无理性测度完成

`Steiner.lean` 已经把 1-循环化成 D = 2^{a+b} − 3ᵃ ∣ 2ᵇ − 1，并用计算验证了 a < 100。
这里补上 a 很大的情形：

* `one_cycle_log_bound`（无条件）：a ≥ 2 的 1-循环满足
  0 < (a+b)·log 2 − a·log 3 < 1/(2ᵃ − 1)。
  也就是 a·log₂3 以指数精度逼近整数 a + b。
* `LogMeasure c ν`：log 2 与 log 3 的线性型下界 |p·log 2 − q·log 3| ≥ c / q^ν（q ≥ 1）。
  这是 Baker 理论（及 Rhin 等人的有效常数）给出的结论，**这里不证明，只作为假设**。
* `one_cycle_of_measure`：在 `LogMeasure c ν` 下，a ≥ 2 的 1-循环满足 c·(2ᵃ − 1) < a^ν。
* `steiner_of_measure`：若 `LogMeasure c ν` 成立，且常数满足 a^ν ≤ c·(2ᵃ − 1)（对所有 a ≥ 100），
  则 G6.A 成立。a < 100 的部分由 `steiner_small` 的计算验证覆盖。

所以 Steiner 定理在 Lean 里只差一个外部输入：log₂3 的一个具体的有效无理性测度。
-/

namespace Collatz

open Real

/-- log 2、log 3 的线性型下界：|p·log 2 − q·log 3| ≥ c / q^ν（q ≥ 1）。（Baker 理论，作为假设） -/
def LogMeasure (c ν : ℝ) : Prop :=
  ∀ p q : ℕ, 1 ≤ q → c / (q : ℝ) ^ ν ≤ |(p : ℝ) * Real.log 2 - q * Real.log 3|

/-- **1-循环的对数界（无条件）**：a ≥ 2 且 D ∣ 2ᵇ − 1 时，
0 < (a+b)·log 2 − a·log 3 < 1/(2ᵃ − 1)。 -/
theorem one_cycle_log_bound {a b : ℕ} (ha : 2 ≤ a) (hlt : (3 : ℤ) ^ a < 2 ^ (a + b))
    (h : ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1)) :
    0 < ((a + b : ℕ) : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 ∧
      ((a + b : ℕ) : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 < 1 / ((2 : ℝ) ^ a - 1) := by
  have hs := one_cycle_size hlt (one_cycle_b_pos hlt) h
  -- 转到 ℝ
  have hltR : (3 : ℝ) ^ a < 2 ^ (a + b) := by exact_mod_cast hlt
  have hsR : (2 : ℝ) ^ (a + b) - 3 ^ a ≤ 2 ^ b - 1 := by exact_mod_cast hs
  have h3 : (0 : ℝ) < 3 ^ a := by positivity
  have h2a : (1 : ℝ) < 2 ^ a := one_lt_pow₀ (by norm_num) (by omega)
  have hlog : ((a + b : ℕ) : ℝ) * Real.log 2 - (a : ℝ) * Real.log 3 =
      Real.log ((2 : ℝ) ^ (a + b) / 3 ^ a) := by
    rw [Real.log_div (by positivity) h3.ne', Real.log_pow, Real.log_pow]
  rw [hlog]
  have hq : 1 < (2 : ℝ) ^ (a + b) / 3 ^ a := by rw [one_lt_div h3]; exact hltR
  refine ⟨Real.log_pos hq, ?_⟩
  calc Real.log ((2 : ℝ) ^ (a + b) / 3 ^ a)
      ≤ (2 : ℝ) ^ (a + b) / 3 ^ a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = ((2 : ℝ) ^ (a + b) - 3 ^ a) / 3 ^ a := by field_simp
    _ ≤ ((2 : ℝ) ^ b - 1) / 3 ^ a := by gcongr
    _ < 1 / ((2 : ℝ) ^ a - 1) := by
      rw [div_lt_div_iff₀ h3 (by linarith), one_mul]
      -- 2ᵇ(2ᵃ − 1) ≤ 3ᵃ − 1，所以 (2ᵇ − 1)(2ᵃ − 1) < 3ᵃ
      have e : (2 : ℝ) ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
      rw [e] at hsR
      have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
      nlinarith

/-- 在 `LogMeasure c ν` 下，a ≥ 2 的 1-循环满足 c·(2ᵃ − 1) < a^ν。 -/
theorem one_cycle_of_measure {c ν : ℝ} (hm : LogMeasure c ν) {a b : ℕ} (ha : 2 ≤ a)
    (hlt : (3 : ℤ) ^ a < 2 ^ (a + b)) (h : ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1)) :
    c * ((2 : ℝ) ^ a - 1) < (a : ℝ) ^ ν := by
  obtain ⟨hpos, hup⟩ := one_cycle_log_bound ha hlt h
  have hlow := hm (a + b) a (by omega)
  rw [abs_of_pos hpos] at hlow
  have haν : (0 : ℝ) < (a : ℝ) ^ ν := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < a)) ν
  have h2a : (0 : ℝ) < 2 ^ a - 1 := by
    have : (1 : ℝ) < 2 ^ a := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hlt' : c / (a : ℝ) ^ ν < 1 / ((2 : ℝ) ^ a - 1) := lt_of_le_of_lt hlow hup
  rw [div_lt_div_iff₀ haν h2a, one_mul] at hlt'
  exact hlt'

/-- **Steiner 定理（条件形式）**：若 log 2、log 3 满足 `LogMeasure c ν`，
且对所有 a ≥ 100 有 a^ν ≤ c·(2ᵃ − 1)，则 1-循环只有平凡的那个。 -/
theorem steiner_of_measure {c ν : ℝ} (hm : LogMeasure c ν)
    (hbig : ∀ a : ℕ, 100 ≤ a → (a : ℝ) ^ ν ≤ c * ((2 : ℝ) ^ a - 1)) : SteinerOneCycle := by
  intro a b ha hlt h
  rcases Nat.lt_or_ge a 100 with hsmall | hlarge
  · exact steiner_small ha hsmall hlt h
  · have h' := (one_cycle_reduce a b (by omega)).1 h
    exact absurd (hbig a hlarge) (not_le.mpr (one_cycle_of_measure hm (by omega) hlt h'))

end Collatz
