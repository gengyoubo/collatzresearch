import CollatzLean.NearMechanicalFinite

/-! # 接近机械词的循环需要多少次交换 -/

namespace Collatz

open Real

/-- 对任意交换链给出显式步数下界。最短交换链也满足同一个下界。 -/
theorem near_mechanical_swap_distance_lower_upTo {K : ℕ} (hRhin : RhinBoundUpTo (1 / 4096) 14 K)
    {n S R a d : ℕ} {w : ℕ → Bool} (hSK : S ≤ K) (hn : 1 ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    min ((n : ℝ) / 4) (min (√(S : ℝ) / 4) (S / (120 * logb 2 S + 112))) < (d : ℝ) + 1 := by
  let x : ℝ := (d : ℝ) + 1
  let B : ℝ := 120 * logb 2 S + 112
  change min ((n : ℝ) / 4) (min (√(S : ℝ) / 4) ((S : ℝ) / B)) < x
  have hx : 0 < x := by dsimp only [x]; positivity
  have hB : 0 < B := by
    have hS : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
    have := logb_nonneg (by norm_num : (1 : ℝ) < 2) hS
    dsimp only [B]
    linarith
  by_cases hlarge : 4 * (d + 1) ≤ n
  · have hmain := near_mechanical_cycle_linear_log_integer_upTo (b := 12) (A := 15)
      hRhin (by norm_num) (by norm_num) hSK le_rfl hlarge hR0 hRS hperiod hmin hswap hagree
    change (S : ℝ) / (4 * x) < 15 * logb 2 S + (2 * x + 2 + 12) at hmain
    have hmult := (div_lt_iff₀ (show 0 < 4 * x by positivity)).mp hmain
    have hpoly : (S : ℝ) < 8 * (x * x) + B * x / 2 := by
      dsimp only [B]
      nlinarith only [hmult]
    apply (min_le_right _ _).trans_lt
    by_contra! h
    obtain ⟨hroot, hlin⟩ := le_min_iff.mp h
    have hsq : x * x ≤ (S : ℝ) / 16 := by
      calc
        x * x ≤ (√(S : ℝ) / 4) * (√(S : ℝ) / 4) :=
          mul_le_mul hroot hroot hx.le (by positivity)
        _ = (√(S : ℝ)) ^ 2 / 16 := by ring
        _ = _ := by rw [sq_sqrt (by positivity)]
    have hlin' := (le_div_iff₀ hB).mp hlin
    have hlin'' : B * x ≤ S := by simpa only [mul_comm] using hlin'
    nlinarith only [hpoly, hsq, hlin'']
  · have h : (n : ℝ) < 4 * x := by
      dsimp only [x]
      exact_mod_cast (show n < 4 * (d + 1) by omega)
    exact (min_le_left _ _).trans_lt (by linarith)
/-- 完整 Rhin 假设的版本（`near_mechanical_swap_distance_lower_upTo` 取 K = S）。 -/
theorem near_mechanical_swap_distance_lower (hRhin : RhinBound (1 / 4096) 14)
    {n S R a d : ℕ} {w : ℕ → Bool} (hn : 1 ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    min ((n : ℝ) / 4) (min (√(S : ℝ) / 4) (S / (120 * logb 2 S + 112))) < (d : ℝ) + 1 :=
  near_mechanical_swap_distance_lower_upTo (hRhin.upTo S) le_rfl hn hR0 hRS hperiod hmin hswap hagree


private theorem sqrt_div_four_le_log_term {S : ℕ} (hS : 2 ^ 20 ≤ S) :
    √(S : ℝ) / 4 ≤ S / (120 * logb 2 S + 112) := by
  let t : ℝ := √(S : ℝ) / 1024
  have hSr : (1024 : ℝ) ^ 2 ≤ S := by
    norm_num
    exact_mod_cast hS
  have ht : 1 ≤ t := by
    have hroot : 1024 ≤ √(S : ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr hSr
    dsimp only [t]
    linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlogt : logb 2 t ≤ 2 * (t - 1) := by
    unfold logb
    apply (div_le_iff₀ hlog2).mpr
    calc
      log t ≤ t - 1 := log_le_sub_one_of_pos ht0
      _ = (t - 1) * 1 := by ring
      _ ≤ (t - 1) * (2 * log 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (by linarith)
      _ = _ := by ring
  have he : (S : ℝ) = (2 : ℝ) ^ (20 : ℕ) * t ^ (2 : ℕ) := by
    dsimp only [t]
    rw [div_pow, sq_sqrt (by positivity)]
    ring
  have hlogS : logb 2 S ≤ 20 + 4 * (t - 1) := by
    rw [he, logb_mul (by positivity) (by positivity : t ^ (2 : ℕ) ≠ 0),
      logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one]
    norm_num
    linarith only [hlogt]
  have hB : 0 < 120 * logb 2 S + 112 := by
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have := logb_nonneg (by norm_num : (1 : ℝ) < 2) hS1
    linarith
  apply (le_div_iff₀ hB).mpr
  calc
    _ ≤ (√(S : ℝ) / 4) * (4096 * t) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht, hlogS]) (by positivity)
    _ = (√(S : ℝ)) ^ 2 := by dsimp only [t]; ring
    _ = S := sq_sqrt (by positivity)

/-- 长度至少为 2²⁰ 时，交换距离受到循环最小值和长度平方根的显式限制。 -/
theorem near_mechanical_swap_distance_sqrt_upTo {K : ℕ} (hRhin : RhinBoundUpTo (1 / 4096) 14 K)
    {n S R a d : ℕ} {w : ℕ → Bool} (hSK : S ≤ K) (hn : 1 ≤ n) (hS : 2 ^ 20 ≤ S)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    min ((n : ℝ) / 4) (√(S : ℝ) / 4) < (d : ℝ) + 1 := by
  have h := near_mechanical_swap_distance_lower_upTo hRhin hSK hn hR0 hRS hperiod hmin hswap hagree
  rwa [min_eq_left (sqrt_div_four_le_log_term hS)] at h
/-- 完整 Rhin 假设的版本（`near_mechanical_swap_distance_sqrt_upTo` 取 K = S）。 -/
theorem near_mechanical_swap_distance_sqrt (hRhin : RhinBound (1 / 4096) 14)
    {n S R a d : ℕ} {w : ℕ → Bool} (hn : 1 ≤ n) (hS : 2 ^ 20 ≤ S)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    min ((n : ℝ) / 4) (√(S : ℝ) / 4) < (d : ℝ) + 1 :=
  near_mechanical_swap_distance_sqrt_upTo (hRhin.upTo S) le_rfl hn hS hR0 hRS hperiod hmin hswap hagree


end Collatz
