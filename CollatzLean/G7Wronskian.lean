import CollatzLean.G7

/-!
# G7 的三项恒等式

C(t) = (∏ xᵢ)(t−1)^k，A(t) = C(t) − B(t)。
沿轨道相乘得到 A(3) = 0。求导消元得到 Wronskian 与 J 的关系，
进而得到 2 A′(3) = J(3) > 0。这里没有调用多项式 ABC 定理。
-/

namespace Collatz.G7
open Polynomial Finset

noncomputable def oddProd (n k : ℕ) : ℝ := ∏ i ∈ oddIdx n k, (T^[i] n : ℝ)

noncomputable def Cpoly (n k : ℕ) : ℝ[X] :=
  Polynomial.C (oddProd n k) * (X - 1) ^ k

noncomputable def Apoly (n k : ℕ) : ℝ[X] := Cpoly n k - Bpoly n k

theorem A_add_B (n k : ℕ) : Apoly n k + Bpoly n k = Cpoly n k :=
  sub_add_cancel _ _

theorem orbit_prod (n k : ℕ) :
    (Bpoly n k).eval 3 * n = oddProd n k * 2 ^ k * (T^[k] n : ℝ) := by
  rw [Bpoly_eval, oddProd, oddIdx, prod_filter, prod_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, Function.iterate_succ_apply', pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
    · have he : (2 : ℝ) * T (T^[k] n) = T^[k] n := by
        exact_mod_cast (show 2 * T (T^[k] n) = T^[k] n by rw [T_of_even h]; omega)
      simp only [ite_eq_right (show T^[k] n % 2 ≠ 1 by omega), mul_one]
      rw [ih, ← he]
      ring
    · have ho : (2 : ℝ) * T (T^[k] n) = 1 + (T^[k] n : ℝ) * 3 := by
        exact_mod_cast (show 2 * T (T^[k] n) = 1 + T^[k] n * 3 by rw [T_of_odd h]; omega)
      simp only [ite_eq_left h]
      rw [mul_right_comm _ _ (n : ℝ), ih, ← ho]
      ring

theorem A_eval_three {n k : ℕ} (hn : 1 ≤ n) (hper : T^[k] n = n) :
    (Apoly n k).eval 3 = 0 := by
  have h := orbit_prod n k
  rw [hper] at h
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Apoly, eval_sub, Cpoly, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one,
    show (3 : ℝ) - 1 = 2 by norm_num, mul_right_cancel₀ hp.ne' h, sub_self]

theorem wronskian (n k : ℕ) :
    derivative (Apoly n (k+1)) * Bpoly n (k+1) -
      Apoly n (k+1) * derivative (Bpoly n (k+1)) =
    Polynomial.C (oddProd n (k+1)) * (X - 1) ^ k * Jpoly n (k+1) := by
  rw [Apoly, Cpoly, map_sub, derivative_mul, derivative_C, derivative_pow_succ,
    map_sub, derivative_X, derivative_one, Jpoly, Lop, Nat.cast_succ, pow_succ]
  ring

theorem J_eq_twice_slope {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n) :
    (Jpoly n k).eval 3 = 2 * (derivative (Apoly n k)).eval 3 := by
  cases k with
  | zero => omega
  | succ k =>
    have h := A_eval_three hn hper
    rw [Apoly, Cpoly, eval_sub, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one,
      show (3 : ℝ) - 1 = 2 by norm_num] at h
    rw [Jpoly_eval_three, Apoly, Cpoly, map_sub, derivative_mul, derivative_C,
      derivative_pow_succ, map_sub, derivative_X, derivative_one]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_zero, eval_one, eval_X,
      show (3 : ℝ) - 1 = 2 by norm_num, Nat.cast_succ, ← sub_eq_zero.mp h, pow_succ]
    ring

theorem A_slope_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n) :
    0 < (derivative (Apoly n k)).eval 3 := by
  have hlen := cycle_len_le hn hper (fun i _ => T_iter_pos hn i) le_rfl
  have hr : (0 : ℝ) < oddCount k n := by exact_mod_cast (show 0 < oddCount k n by omega)
  have hpos := (mul_pos (sub_pos.mpr one_lt_logb) hr).trans_le (ratio_ge hn hk hper)
  rw [ratio, J_eq_twice_slope hn hk hper, lt_div_iff₀ (Bpoly_eval_three_pos n k)] at hpos
  linarith

theorem Lop_Cpoly (n k : ℕ) : Lop k (Cpoly n k) = 0 := by
  cases k with
  | zero => simp [Cpoly, Lop]
  | succ k =>
    rw [Lop, Cpoly, derivative_mul, derivative_pow_succ, derivative_C,
      map_sub, derivative_X, derivative_one, Nat.cast_succ, pow_succ]
    ring

/-- 每次求导消元都可从 A 一侧计算。 -/
theorem Lop_iter_A (n k p : ℕ) :
    (Lop k)^[p+1] (Apoly n k) = -Jp n k (p+1) := by
  induction p with
  | zero =>
    change Lop k (Apoly n k) = -Lop k (Bpoly n k)
    have h := Lop_Cpoly n k
    rw [Lop] at h
    rw [Apoly, Lop, Lop, map_sub]
    linear_combination h
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih, Jp, Jp,
      Function.iterate_succ_apply' (Lop k) (p+1), Lop, Lop, map_neg]
    ring

/-- 正权重给出对所有阶数的统一改进。 -/
theorem ratio_pow_le (n k p : ℕ) : ratio n k ^ p ≤ ratioP n k p := by
  let s := range (oddCount k n + 1)
  let w := fun m : ℕ => (Bu n k).coeff m * 2 ^ m / (Bpoly n k).eval 3
  let z := fun m : ℕ => (k : ℝ) - m
  have hw : ∀ i ∈ s, 0 ≤ w i := fun i _ =>
    div_nonneg (mul_nonneg (coeff_Bu_nonneg n k i) (by positivity))
      (Bpoly_eval_three_pos n k).le
  have hs : ∑ i ∈ s, w i = 1 := by
    unfold w s
    rw [← Finset.sum_div, ← Bpoly_eval_three_sum, div_self (Bpoly_eval_three_pos n k).ne']
  have hz : ∀ i ∈ s, 0 ≤ z i := by
    intro i hi
    have hi' := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans (oddCount_le n k)
    exact sub_nonneg.mpr (by exact_mod_cast hi')
  have he (j : ℕ) : ratioP n k j = ∑ i ∈ s, w i * z i ^ j := by
    rw [ratioP, Jp_eval_three, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold w z
    ring
  rw [← ratioP_one, he, he]
  simpa only [pow_one] using Real.pow_arith_mean_le_arith_mean_pow s w z hw hs hz p

theorem ratioP_ge_sharp {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (p : ℕ) :
    ((Real.logb 2 3 - 2/3) * oddCount k n) ^ p ≤ ratioP n k p := by
  have h0 : 0 ≤ Real.logb 2 3 - 2/3 := by linarith [one_lt_logb]
  refine (pow_le_pow_left₀ (mul_nonneg h0 (Nat.cast_nonneg _)) ?_ p).trans (ratio_pow_le n k p)
  rw [ratio_eq, sub_mul]
  linarith [logb_mul_le_len hn hk hper, sum_le n k]

end Collatz.G7
