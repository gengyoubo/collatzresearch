import CollatzLean.GcdBound

/-!
# D 与 c 由同一组数拼成（伸缩和），以及循环点的几何级数

对长度 k 的串 w，令 aₜ = 第 t 步**之后**（t+1 … k−1）的奇数步个数，uₜ = 3^{aₜ}·2ᵗ。
把 uₜ 按奇偶分组：N = 奇数位之和，P = 偶数位之和。

* `wRem_eq_oddSum`：c = N。
* `evenSum_add`：P + 3ʲ = 2ᵏ + N，即 **D = 2ᵏ − 3ʲ = P − N**（`wD_eq_sub`）。
* `dvd_oddSum_iff`：D ∣ N ⇔ D ∣ (P + N)。所以整数循环 ⇔ 同一组数的有符号和整除无符号和。
* `hasSum_cycle_point`：3ʲ < 2ᵏ 时，c/D = Σᵢ (c/2ᵏ)·(3ʲ/2ᵏ)ⁱ（把串无限重复的几何级数）。
-/

namespace Collatz

/-- aₜ：第 t+1 … k−1 位中奇数步的个数。 -/
def oddAfter (w : ℕ → Bool) (t k : ℕ) : ℕ := ∑ i ∈ Finset.Ico (t + 1) k, bit (w i)

/-- uₜ = 3^{aₜ}·2ᵗ。 -/
def uTerm (w : ℕ → Bool) (k t : ℕ) : ℕ := 3 ^ oddAfter w t k * 2 ^ t

/-- N = 奇数位上 uₜ 之和。 -/
def oddSum (w : ℕ → Bool) (k : ℕ) : ℕ := ∑ t ∈ Finset.range k, bit (w t) * uTerm w k t

/-- P = 偶数位上 uₜ 之和。 -/
def evenSum (w : ℕ → Bool) (k : ℕ) : ℕ := ∑ t ∈ Finset.range k, bit (!w t) * uTerm w k t

theorem oddAfter_succ (w : ℕ → Bool) {t k : ℕ} (ht : t < k) :
    oddAfter w t (k + 1) = oddAfter w t k + bit (w k) := by
  unfold oddAfter
  rw [Finset.sum_Ico_succ_top (by omega)]

theorem oddAfter_self (w : ℕ → Bool) (k : ℕ) : oddAfter w k (k + 1) = 0 := by
  simp [oddAfter]

theorem uTerm_succ (w : ℕ → Bool) {t k : ℕ} (ht : t < k) :
    uTerm w (k + 1) t = 3 ^ bit (w k) * uTerm w k t := by
  unfold uTerm; rw [oddAfter_succ w ht, pow_add]; ring

theorem uTerm_last (w : ℕ → Bool) (k : ℕ) : uTerm w (k + 1) k = 2 ^ k := by
  simp [uTerm, oddAfter_self]

/-- 加权和的递推：在末尾加一位 b，原来的项都乘 3ᵇ，新项是 (权重)·2ᵏ。 -/
theorem weighted_succ (w : ℕ → Bool) (f : Bool → ℕ) (k : ℕ) :
    ∑ t ∈ Finset.range (k + 1), f (w t) * uTerm w (k + 1) t =
      3 ^ bit (w k) * ∑ t ∈ Finset.range k, f (w t) * uTerm w k t + f (w k) * 2 ^ k := by
  rw [Finset.sum_range_succ, uTerm_last, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [uTerm_succ w (Finset.mem_range.mp ht)]; ring

theorem oddSum_succ (w : ℕ → Bool) (k : ℕ) :
    oddSum w (k + 1) = 3 ^ bit (w k) * oddSum w k + bit (w k) * 2 ^ k :=
  weighted_succ w bit k

theorem evenSum_succ (w : ℕ → Bool) (k : ℕ) :
    evenSum w (k + 1) = 3 ^ bit (w k) * evenSum w k + bit (!w k) * 2 ^ k :=
  weighted_succ w (fun b => bit (!b)) k

/-- **c = N**：常数项就是奇数位上 uₜ 之和。 -/
theorem wRem_eq_oddSum (w : ℕ → Bool) (k : ℕ) : wRem w k = oddSum w k := by
  induction k with
  | zero => simp [wRem, oddSum]
  | succ k ih => rw [wRem, oddSum_succ, ih]

/-- **伸缩和**：P + 3ʲ = 2ᵏ + N。 -/
theorem evenSum_add (w : ℕ → Bool) (k : ℕ) :
    evenSum w k + 3 ^ wOdd w k = 2 ^ k + oddSum w k := by
  induction k with
  | zero => simp [evenSum, oddSum, wOdd]
  | succ k ih =>
    rw [evenSum_succ, oddSum_succ, wOdd, pow_add, pow_succ]
    cases h : w k
    · simp only [bit, Bool.not_false, ite_true]
      simp only [Bool.false_eq_true, ite_false, pow_zero, one_mul, mul_one, zero_mul, add_zero]
      omega
    · simp only [bit, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, pow_one, zero_mul,
        add_zero, one_mul]
      nlinarith [ih]

/-- **D = P − N**（在 ℤ 中）。 -/
theorem wD_eq_sub (w : ℕ → Bool) (k : ℕ) :
    wD w k = (evenSum w k : ℤ) - oddSum w k := by
  have h := evenSum_add w k
  have h' : ((evenSum w k + 3 ^ wOdd w k : ℕ) : ℤ) = ((2 ^ k + oddSum w k : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  unfold wD
  linarith

/-- **循环条件的对称形式**：D ∣ N ⇔ D ∣ (P + N)（k ≥ 1，D 为奇数）。 -/
theorem dvd_oddSum_iff (w : ℕ → Bool) (n : ℕ) :
    wD w (n + 1) ∣ (oddSum w (n + 1) : ℤ) ↔
      wD w (n + 1) ∣ ((evenSum w (n + 1) : ℤ) + oddSum w (n + 1)) := by
  have e : (evenSum w (n + 1) : ℤ) + oddSum w (n + 1) = wD w (n + 1) + 2 * oddSum w (n + 1) := by
    rw [wD_eq_sub]; ring
  rw [e, dvd_add_right (dvd_refl _)]
  constructor
  · intro h; exact dvd_mul_of_dvd_right h 2
  · intro h
    exact (D_coprime_two n (wOdd w (n + 1))).dvd_of_dvd_mul_left h

/-- 整数循环条件 D ∣ c 的对称形式：D ∣ (P + N)。 -/
theorem cycle_iff_signedSum (w : ℕ → Bool) (n : ℕ) :
    wD w (n + 1) ∣ (wRem w (n + 1) : ℤ) ↔
      wD w (n + 1) ∣ ((evenSum w (n + 1) : ℤ) + oddSum w (n + 1)) := by
  rw [wRem_eq_oddSum]; exact dvd_oddSum_iff w n

/-- **几何级数**：3ʲ < 2ᵏ 时，循环点 c/D 等于把串无限重复的级数 Σᵢ (c/2ᵏ)·(3ʲ/2ᵏ)ⁱ。 -/
theorem hasSum_cycle_point (w : ℕ → Bool) (k : ℕ) (hlt : 3 ^ wOdd w k < 2 ^ k) :
    HasSum (fun i : ℕ => ((wRem w k : ℝ) / 2 ^ k) * ((3 : ℝ) ^ wOdd w k / 2 ^ k) ^ i)
      ((wRem w k : ℝ) / ((2 : ℝ) ^ k - 3 ^ wOdd w k)) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hlt' : (3 : ℝ) ^ wOdd w k < 2 ^ k := by exact_mod_cast hlt
  have hr0 : (0 : ℝ) ≤ (3 : ℝ) ^ wOdd w k / 2 ^ k := by positivity
  have hr1 : (3 : ℝ) ^ wOdd w k / 2 ^ k < 1 := (div_lt_one h2).mpr hlt'
  have hs := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((wRem w k : ℝ) / 2 ^ k)
  convert hs using 1
  have hD : (2 : ℝ) ^ k - 3 ^ wOdd w k ≠ 0 := by linarith
  field_simp

end Collatz
