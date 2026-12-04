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

**扩大计算覆盖**（文件后半）：1-循环要求 D ≤ 2ᵇ − 1，这只是大小条件，不需要整除。
`sizeGo` 递推地检查它，内核在几秒内验证了 2 ≤ a < 20002（`steiner_size_small`）。
于是 `steiner_of_measure_big` 只要求 a ≥ 20002 时 a^ν ≤ c·(2ᵃ − 1)：
例如 c = 1/100 时 ν ≤ 1399 都可以，任何粗糙的有效测度都够用。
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

/-! ## 只比较大小的计算检查：把计算覆盖扩大到 a < 20002

1-循环要求 D = 2^{a+b} − 3ᵃ ≤ 2ᵇ − 1（`one_cycle_size`），根本不需要看整除。
记 2ˢ 为大于 3ᵃ 的最小的 2 的幂：
* 若 a + b > s，则 D > 2^{a+b−1} ≥ 2^{b+1}，大小条件自动不成立；
* 若 a + b = s，则只需检查 2ˢ ≤ 2ᵃ·(2ˢ − 3ᵃ)，即 D ≥ 2ᵇ。

`sizeGo` 递推地维护 (3ᵃ, 2ᵃ, 2ˢ)，每步只做几次乘法，所以内核能很快检查到 a ≈ 20000。 -/

/-- 状态 (p, q, t) = (3ᵃ, 2ᵃ, 2ˢ)：检查 t ≤ q·(t − p)，然后走到 a + 1。 -/
def sizeGo : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n + 1, p, q, t =>
    (t ≤ q * (t - p)) && sizeGo n (3 * p) (2 * q) (if 3 * p < 2 * t then 2 * t else 4 * t)

/-- `sizeGo` 的含义：从 (3ᵃ, 2ᵃ, 2ˢ) 出发、走 n 步都通过，则对 a ≤ a + i < a + n，
存在 s′ 使 3^{a+i} < 2^{s′} ≤ 2·3^{a+i} 且 2^{s′} ≤ 2^{a+i}·(2^{s′} − 3^{a+i})。 -/
theorem sizeGo_spec (n : ℕ) : ∀ a s : ℕ, 3 ^ a < 2 ^ s → 2 ^ s ≤ 2 * 3 ^ a →
    sizeGo n (3 ^ a) (2 ^ a) (2 ^ s) = true →
    ∀ i < n, ∃ s', 3 ^ (a + i) < 2 ^ s' ∧ 2 ^ s' ≤ 2 * 3 ^ (a + i) ∧
      2 ^ s' ≤ 2 ^ (a + i) * (2 ^ s' - 3 ^ (a + i)) := by
  induction n with
  | zero => intro a s _ _ _ i hi; omega
  | succ n ih =>
    intro a s h1 h2 h i hi
    simp only [sizeGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, hrest⟩ := h
    rcases i with _ | j
    · exact ⟨s, by simpa using h1, by simpa using h2, by simpa using h0⟩
    · have e3 : 3 * 3 ^ a = 3 ^ (a + 1) := by ring
      have e2 : 2 * 2 ^ a = 2 ^ (a + 1) := by ring
      have es1 : 2 * 2 ^ s = 2 ^ (s + 1) := by ring
      have es2 : 4 * 2 ^ s = 2 ^ (s + 2) := by ring
      have key : ∃ s₁, 3 ^ (a + 1) < 2 ^ s₁ ∧ 2 ^ s₁ ≤ 2 * 3 ^ (a + 1) ∧
          sizeGo n (3 ^ (a + 1)) (2 ^ (a + 1)) (2 ^ s₁) = true := by
        rw [e2] at hrest
        split_ifs at hrest with hc
        · refine ⟨s + 1, ?_, ?_, ?_⟩
          · rw [← e3, ← es1]; exact hc
          · rw [← e3, ← es1]; omega
          · rw [← e3, ← es1]; exact hrest
        · refine ⟨s + 2, ?_, ?_, ?_⟩
          · rw [← e3, ← es2]; omega
          · rw [← e3, ← es2]; omega
          · rw [← e3, ← es2]; exact hrest
      obtain ⟨s₁, k1, k2, k3⟩ := key
      have := ih (a + 1) s₁ k1 k2 k3 j (by omega)
      rwa [show a + 1 + j = a + (j + 1) by omega] at this

/-- 若 3ᵃ < 2ˢ ≤ 2·3ᵃ 且 2ˢ ≤ 2ᵃ·(2ˢ − 3ᵃ)，则 a ≥ 2 时不存在 1-循环的 (a, b)。 -/
theorem not_one_cycle_of_size {a b s : ℕ} (ha : 2 ≤ a) (hlt : (3 : ℤ) ^ a < 2 ^ (a + b))
    (h : ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1))
    (h1 : 3 ^ a < 2 ^ s) (h2 : 2 ^ s ≤ 2 * 3 ^ a) (h3 : 2 ^ s ≤ 2 ^ a * (2 ^ s - 3 ^ a)) :
    False := by
  have hs := one_cycle_size hlt (one_cycle_b_pos hlt) h
  have h1' : (3 : ℤ) ^ a < 2 ^ s := by exact_mod_cast h1
  have h2' : (2 : ℤ) ^ s ≤ 2 * 3 ^ a := by exact_mod_cast h2
  have h3' : (2 : ℤ) ^ s ≤ 2 ^ a * (2 ^ s - 3 ^ a) := by
    have := (Nat.cast_le (α := ℤ)).2 h3
    push_cast [Nat.cast_sub h1.le] at this
    exact this
  have e : (2 : ℤ) ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
  have hX : (4 : ℤ) ≤ 2 ^ a := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) ha
    simpa using this
  have hY : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  rcases lt_trichotomy (a + b) s with hlt' | heq | hgt
  · -- a + b < s：2·2^{a+b} ≤ 2ˢ ≤ 2·3ᵃ，与 3ᵃ < 2^{a+b} 矛盾
    have : (2 : ℤ) ^ (a + b + 1) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hlt'
    rw [pow_succ] at this
    linarith
  · -- a + b = s：h3 化为 2ᵇ ≤ D，与 D ≤ 2ᵇ − 1 矛盾
    rw [← heq, e] at h3'
    have : (2 : ℤ) ^ b ≤ 2 ^ a * 2 ^ b - 3 ^ a :=
      le_of_mul_le_mul_left (by rw [mul_comm]; linarith) (by positivity)
    rw [e] at hs
    linarith
  · -- a + b > s：2·2ˢ ≤ 2^{a+b}，所以 D > 2^{a+b}/2 ≥ 2·2ᵇ
    have : (2 : ℤ) ^ (s + 1) ≤ 2 ^ (a + b) := pow_le_pow_right₀ (by norm_num) hgt
    rw [pow_succ, e] at this
    rw [e] at hs
    have : (4 : ℤ) * 2 ^ b ≤ 2 ^ a * 2 ^ b := by nlinarith
    linarith

/-- 内核计算：a = 2, 3, …, 20001 全部通过大小检查。 -/
theorem sizeGo_ok : sizeGo 20000 (3 ^ 2) (2 ^ 2) (2 ^ 4) = true := by decide +kernel

/-- **2 ≤ a < 20002 时没有 1-循环**（只用大小，不用整除）。 -/
theorem steiner_size_small {a b : ℕ} (ha : 2 ≤ a) (ha' : a < 20002)
    (hlt : (3 : ℤ) ^ a < 2 ^ (a + b)) (h : ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1)) : False := by
  obtain ⟨s, h1, h2, h3⟩ :=
    sizeGo_spec 20000 2 4 (by norm_num) (by norm_num) sizeGo_ok (a - 2) (by omega)
  rw [show 2 + (a - 2) = a by omega] at h1 h2 h3
  exact not_one_cycle_of_size ha hlt h h1 h2 h3

/-- **Steiner 定理（条件形式，门槛 20002）**：只要 `LogMeasure c ν` 成立，
且对所有 a ≥ 20002 有 a^ν ≤ c·(2ᵃ − 1)，1-循环就只有平凡的那个。
例如 c = 1/100 时，任何 ν ≤ 1399 都满足这个数值条件，所以只需要一个非常粗糙的有效无理性测度。 -/
theorem steiner_of_measure_big {c ν : ℝ} (hm : LogMeasure c ν)
    (hbig : ∀ a : ℕ, 20002 ≤ a → (a : ℝ) ^ ν ≤ c * ((2 : ℝ) ^ a - 1)) : SteinerOneCycle := by
  intro a b ha hlt h
  rcases Nat.lt_or_ge a 2 with h1 | h2
  · exact steiner_small ha (by omega) hlt h
  have h' := (one_cycle_reduce a b (by omega)).1 h
  rcases Nat.lt_or_ge a 20002 with hsmall | hlarge
  · exact (steiner_size_small h2 hsmall hlt h').elim
  · exact absurd (hbig a hlarge) (not_le.mpr (one_cycle_of_measure hm h2 hlt h'))

/-! ## 从 `LamLower` 直接得到 G6.A

`LamLower` 与 E. Merle 的仓库 *one-obstruction-three-faces-lean*（CC BY 4.0，
https://github.com/ericmerle3789/one-obstruction-three-faces-lean ，文件夹 `logs23/`）中的冻结命题
`Logs23.lam_lower` 逐字相同：那里 `Lam k l = ((k + l : ℕ) : ℝ) * log 2 − k * log 3`。
该仓库声称在 Lean 4.34.0 / Mathlib v4.34.0 下无假设地证明了它（`Logs23.lam_lower_thm`，
只用标准公理）；本项目**尚未**移植或复核那份证明，这里只把它作为命题使用。 -/

/-- 对 k > 20000：1/(2ᵏ − 1) ≤ |(k + l)·log 2 − k·log 3|（即 `Logs23.lam_lower`）。 -/
def LamLower : Prop :=
  ∀ k l : ℕ, 20000 < k →
    1 / ((2 : ℝ) ^ k - 1) ≤ |((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|

/-- **G6.A（Steiner 定理）由 `LamLower` 推出**：a < 20002 用计算（`steiner_small`、`steiner_size_small`），
a > 20000 时 `one_cycle_log_bound` 给出 0 < Λ < 1/(2ᵃ − 1)，与 `LamLower` 矛盾。 -/
theorem steiner_of_lam_lower (hL : LamLower) : SteinerOneCycle := by
  intro a b ha hlt h
  rcases Nat.lt_or_ge a 2 with h1 | h2
  · exact steiner_small ha (by omega) hlt h
  have h' := (one_cycle_reduce a b (by omega)).1 h
  rcases Nat.lt_or_ge a 20002 with hsmall | hlarge
  · exact (steiner_size_small h2 hsmall hlt h').elim
  · obtain ⟨hpos, hup⟩ := one_cycle_log_bound h2 hlt h'
    have := hL a b (by omega)
    rw [abs_of_pos hpos] at this
    exact absurd hup (not_lt.mpr this)

end Collatz
