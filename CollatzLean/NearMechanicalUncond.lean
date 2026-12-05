import CollatzLean.NearMechanicalDistance
import CollatzLean.ShortCycleWindows
import CollatzLean.DoubleSwapFinal

/-!
# 去掉 Rhin 假设：周期 S ≤ qBr′ ≈ 6.34·10¹⁰⁰ 的循环

`CycleMin.RhinBound (1/4096) 14`（Λ = k·log 2 − j·log 3 ≥ k^{−14}/4096）是 Baker–Rhin 理论的结果，
项目里一直作为假设。它只在循环自己的 (S, R) 处被用到一次（`cycle_min_rhin`）。
这里对 **k ≤ qBr′** 无条件地证明它（`rhin14_upTo_qBr`），分三段：

* j = 0：Λ = k·log 2 ≥ log 2；
* 0 < j < 10781274：log₂3 的相邻渐近分数 16785921/10590737 < log₂3 < 17087915/10781274
  构成幺模基（`Logs23.gap_of_unimodular`），所以 Λ ≥ |16785921·log 2 − 10590737·log 3| ≥ 5·10⁻⁸，
  而 k ≥ 2 时 k^{−14}/4096 ≤ 2^{−26}；
* 10781274 ≤ j < qBr′：Λ ≥ 10⁻¹⁰¹（`bridge_gap_thm`、`bridge_value_thm`），
  而 4096·k¹⁴ ≥ 4096·10781274¹⁴ > 10¹⁰¹。

（j ≥ qBr′ 时 Logs23 只给出 exp(−10¹²ν⁵)，比任何多项式下界都弱，所以这个范围仍需 Rhin。）

上游的推理链（`CycleMin`、`NearMechanicalCycle`、`NearMechanicalFinite`、`NearMechanicalDistance`、
`RotationMismatches`、`ShortCycleWindows`）都已改写成只要求 `RhinBoundUpTo C μ K` 加 `S ≤ K` 的
`*_upTo` 版本（原名定理保留为 K = S 的包装）。取 K = qBr′，这里得到全部无条件推论 `*_uncond`：

* `cycle_log_min_le_uncond`：周期 S ≤ qBr′ 的循环，最小元素 n 满足 log₂ n ≤ 15·log₂ S + log₂(4096/3)；
* 近机械串：`near_mechanical_cycle_linear_log_uncond`、`_linear_log_integer_uncond`、
  `_length_lt_dyadic_uncond`、`_length_lt_of_check_uncond`、`near_mechanical_finite_verification_uncond`、
  `near_mechanical_cycle_length_bounded_uncond`、`near_mechanical_one_swap_only_trivial_uncond`、
  `near_mechanical_six_swaps_only_trivial_uncond`；
* 交换距离：`near_mechanical_swap_distance_lower_uncond`、`near_mechanical_swap_distance_sqrt_uncond`；
* 旋转失配：`cycle_min_rotation_mismatch_rhin14_lower_uncond`、`cycle_min_rotation_mismatch_log_lower_uncond`、
  `cycle_period_bounded_of_rotation_mismatches_uncond`；
* 短窗口：`cycle_check_short_windows_of_width_uncond`、`cycle_check_short_windows_of_nat_width_uncond`。
-/

namespace Collatz

open Real

/-! ## 第二对渐近分数 -/

def pSm : ℕ := 16785921
def qSm : ℕ := 10590737
def pSm' : ℕ := 17087915
def qSm' : ℕ := 10781274

theorem unimod_sm : (pSm' : ℤ) * qSm - pSm * qSm' = 1 := by decide +kernel

theorem e₁_sm_rat :
    (pSm : ℚ) * Logs23.L2hi - qSm * (Logs23.L2lo + Logs23.L32lo) ≤ -(1 / 20000000) := by
  decide +kernel

theorem e₂_sm_rat : 0 < (pSm' : ℚ) * Logs23.L2lo - qSm' * (Logs23.L2hi + Logs23.L32hi) := by
  decide +kernel

theorem e₁_sm_le : (pSm : ℝ) * Real.log 2 - (qSm : ℝ) * Real.log 3 ≤ -(1 / 20000000) := by
  obtain ⟨-, h2⟩ := Logs23.log_two_bounds
  obtain ⟨h3, -⟩ := Logs23.log_three_bounds
  have hr : ((pSm : ℚ) * Logs23.L2hi - qSm * (Logs23.L2lo + Logs23.L32lo) : ℝ) ≤
      ((-(1 / 20000000) : ℚ) : ℝ) := by
    exact_mod_cast e₁_sm_rat
  push_cast at hr h3
  have hp : (0 : ℝ) ≤ pSm := by positivity
  have hq : (0 : ℝ) ≤ qSm := by positivity
  nlinarith

theorem e₂_sm_pos : 0 < (pSm' : ℝ) * Real.log 2 - (qSm' : ℝ) * Real.log 3 := by
  obtain ⟨h1, -⟩ := Logs23.log_two_bounds
  obtain ⟨-, h4⟩ := Logs23.log_three_bounds
  have hr : ((0 : ℚ) : ℝ) < ((pSm' : ℚ) * Logs23.L2lo - qSm' * (Logs23.L2hi + Logs23.L32hi) : ℝ) := by
    exact_mod_cast e₂_sm_rat
  push_cast at hr h4
  have hp : (0 : ℝ) ≤ pSm' := by positivity
  have hq : (0 : ℝ) ≤ qSm' := by positivity
  nlinarith

/-! ## Rhin 下界在 k ≤ qBr′ 时成立 -/

/-- **Rhin 下界（无条件，k ≤ qBr′）**：3^j < 2^k、1 ≤ k ≤ qBr′ ⇒ k·log 2 − j·log 3 ≥ k^{−14}/4096。 -/
theorem rhin14_upTo_qBr : RhinBoundUpTo (1 / 4096) 14 Logs23.qBr' := by
  intro k j hk hkQ hlt
  have hjk : j < k := R_lt_k_of_pow hlt
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hrpow : (k : ℝ) ^ (-(14 : ℝ)) = ((k : ℝ) ^ (14 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hk0.le, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow]
  have hΛpos : (j : ℝ) * Real.log 3 < (k : ℝ) * Real.log 2 := by
    have h : (3 : ℝ) ^ j < 2 ^ k := by exact_mod_cast hlt
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have hpos : 0 < (k : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3 := by linarith
  have hX0 : (0 : ℝ) ≤ ((k : ℝ) ^ (14 : ℕ))⁻¹ := by positivity
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · -- j = 0
    subst hj0
    have hX1 : ((k : ℝ) ^ (14 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hkR)
    have hl2 := Real.log_two_gt_d9
    have hkl : Real.log 2 ≤ (k : ℝ) * Real.log 2 := by nlinarith
    have h0 : ((0 : ℕ) : ℝ) * Real.log 3 = 0 := by simp
    linarith
  · have hk2 : 2 ≤ k := by omega
    rcases lt_or_ge j qSm' with hjs | hjs
    · -- 0 < j < 10781274：第二对渐近分数
      have he₁ := e₁_sm_le
      have h₁ : (pSm : ℝ) * Real.log 2 - (qSm : ℝ) * Real.log 3 < 0 := by linarith
      have hgap := Logs23.gap_of_unimodular unimod_sm h₁ e₂_sm_pos j (k : ℤ) hj0 hjs
      rw [Int.cast_natCast, abs_of_neg h₁, abs_of_pos hpos] at hgap
      have hk2R : (2 : ℝ) ^ (14 : ℕ) ≤ (k : ℝ) ^ (14 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk2) 14
      have hinv : ((k : ℝ) ^ (14 : ℕ))⁻¹ ≤ ((2 : ℝ) ^ (14 : ℕ))⁻¹ := inv_anti₀ (by positivity) hk2R
      have e2 : ((2 : ℝ) ^ (14 : ℕ))⁻¹ = 1 / 16384 := by norm_num
      rw [e2] at hinv
      linarith
    · -- 10781274 ≤ j < qBr′：桥
      have hjQ : j < Logs23.qBr' := by omega
      have hgap := Logs23.bridge_gap_thm j (k : ℤ) hj0 hjQ
      have hval := Logs23.bridge_value_thm
      unfold Logs23.bridge_value at hval
      rw [Int.cast_natCast] at hgap
      have hL : (1 : ℝ) / 10 ^ 101 ≤ (k : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3 := by
        have := hval.trans hgap
        rwa [abs_of_pos hpos] at this
      have hN : 10 ^ 101 ≤ 4096 * k ^ 14 := by
        have h1 : 10 ^ 101 ≤ 4096 * qSm' ^ 14 := by decide +kernel
        have h2 : qSm' ^ 14 ≤ k ^ 14 := Nat.pow_le_pow_left (by omega) 14
        omega
      have hNR : (10 : ℝ) ^ 101 ≤ 4096 * (k : ℝ) ^ (14 : ℕ) := by exact_mod_cast hN
      have e : (1 / 4096 : ℝ) * ((k : ℝ) ^ (14 : ℕ))⁻¹ = 1 / (4096 * (k : ℝ) ^ (14 : ℕ)) := by
        rw [one_div, one_div, mul_inv]
      rw [e]
      exact (one_div_le_one_div_of_le (by positivity) hNR).trans hL

/-! # 无条件推论（S ≤ qBr′） -/

/-! ## 循环最小元素 -/

/-- **周期 S ≤ qBr′ 的循环，最小元素至多是 S 的多项式（无条件）**：
log₂ n ≤ 15·log₂ S − log₂(3/4096)。 -/
theorem cycle_log_min_le_uncond {n S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S) (hSQ : S ≤ Logs23.qBr')
    (hper : T^[S] n = n) (hmin : ∀ t < S, n ≤ T^[t] n) :
    Real.logb 2 n ≤ ((14 : ℝ) + 1) * Real.logb 2 S - Real.logb 2 (3 * (1 / 4096)) :=
  cycle_log_min_le_of_rhin_upTo (by norm_num) rhin14_upTo_qBr hn hS hSQ hper hmin

/-! ## 近机械串（`NearMechanicalCycle`、`NearMechanicalFinite`） -/

/-- `near_mechanical_cycle_linear_log` 的无条件版：周期 S ≤ qBr′ 时不需要 Rhin 假设。 -/
theorem near_mechanical_cycle_linear_log_uncond {n S R a d : ℕ} {w : ℕ → Bool}
    (hSQ : S ≤ Logs23.qBr') (hn : 1 ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w) (hagree : ∀ t < S, w t = trajWord n t)
    (hnlarge : 8 * ((d : ℝ) + 1) / (3 * log 2) ≤ n) :
    (S : ℝ) / (4 * ((d : ℝ) + 1)) <
      ((14 : ℝ) + 1) * logb 2 S + ((d : ℝ) + 1) * logb 2 3 + 2 - logb 2 (3 * (1 / 4096)) :=
  near_mechanical_cycle_linear_log_upTo (by norm_num) rhin14_upTo_qBr hSQ hn hR0 hRS hperiod hmin
    hswap hagree hnlarge

/-- `near_mechanical_cycle_linear_log_integer` 的无条件版：周期 S ≤ qBr′ 时不需要 Rhin 假设。 -/
theorem near_mechanical_cycle_linear_log_integer_uncond {d A b : ℕ}
    (hC : 1 / (2 : ℝ) ^ b ≤ (1 / 4096)) (hμ : (14 : ℝ) + 1 ≤ A) {n S R a e : ℕ} {w : ℕ → Bool}
    (hSQ : S ≤ Logs23.qBr') (hed : e ≤ d) (hn : 4 * (d + 1) ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) e w) (hagree : ∀ t < S, w t = trajWord n t) :
    (S : ℝ) / (4 * ((d : ℝ) + 1)) <
      A * logb 2 S + (2 * ((d : ℝ) + 1) + 2 + b) :=
  near_mechanical_cycle_linear_log_integer_upTo rhin14_upTo_qBr hC hμ hSQ hed hn hR0 hRS hperiod
    hmin hswap hagree

/-- `near_mechanical_cycle_length_lt_dyadic` 的无条件版：周期 S ≤ qBr′ 时不需要 Rhin 假设。 -/
theorem near_mechanical_cycle_length_lt_dyadic_uncond {d A b q : ℕ}
    (hC : 1 / (2 : ℝ) ^ b ≤ (1 / 4096)) (hμ : (14 : ℝ) + 1 ≤ A)
    (hcert : (4 * (d + 1)) * (A * (q + 1) + (2 * (d + 1) + 2 + b)) ≤ 2 ^ q) {n S R a e : ℕ}
    {w : ℕ → Bool} (hSQ : S ≤ Logs23.qBr') (hed : e ≤ d) (hn : 4 * (d + 1) ≤ n) (hR0 : 0 < R)
    (hRS : R < S) (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) e w) (hagree : ∀ t < S, w t = trajWord n t) :
    S < min (2 ^ q) ((4 * (d + 1)) * (A * q + (2 * (d + 1) + 2 + b))) :=
  near_mechanical_cycle_length_lt_dyadic_upTo rhin14_upTo_qBr hC hμ hcert hSQ hed hn hR0 hRS
    hperiod hmin hswap hagree

/-- `near_mechanical_cycle_length_lt_of_check` 的无条件版：周期 S ≤ qBr′ 时不需要 Rhin 假设。 -/
theorem near_mechanical_cycle_length_lt_of_check_uncond {d A b q H : ℕ}
    (hC : 1 / (2 : ℝ) ^ b ≤ (1 / 4096)) (hμ : (14 : ℝ) + 1 ≤ A)
    (hcert : (4 * (d + 1)) * (A * (q + 1) + (2 * (d + 1) + 2 + b)) ≤ 2 ^ q)
    (hcheck : checkSmallCycleMinima (4 * (d + 1)) H = true) {n S R a e : ℕ} {w : ℕ → Bool}
    (hSQ : S ≤ Logs23.qBr') (hed : e ≤ d) (hn : 1 < n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) e w) (hagree : ∀ t < S, w t = trajWord n t) :
    S < min (2 ^ q) ((4 * (d + 1)) * (A * q + (2 * (d + 1) + 2 + b))) :=
  near_mechanical_cycle_length_lt_of_check_upTo rhin14_upTo_qBr hC hμ hcert hcheck hSQ hed hn hR0
    hRS hperiod hmin hswap hagree

/-- `near_mechanical_finite_verification` 的无条件版：周期 S ≤ qBr′ 时不需要 Rhin 假设。 -/
theorem near_mechanical_finite_verification_uncond {d A b q M H : ℕ}
    (hC : 1 / (2 : ℝ) ^ b ≤ (1 / 4096)) (hμ : (14 : ℝ) + 1 ≤ A)
    (hcert : (4 * (d + 1)) * (A * (q + 1) + (2 * (d + 1) + 2 + b)) ≤ 2 ^ q) (hM : 4 * (d + 1) ≤ M)
    (hsmall : checkSmallCycleMinima M H = true)
    (hwords : checkNearMechanicalWords
      (min (2 ^ q) ((4 * (d + 1)) * (A * q + (2 * (d + 1) + 2 + b)))) M d = true)
    {n S R a e : ℕ} {w : ℕ → Bool} (hSQ : S ≤ Logs23.qBr') (hed : e ≤ d) (hn : 1 < n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : False :=
  near_mechanical_finite_verification_upTo rhin14_upTo_qBr hC hμ hcert hM hsmall hwords hSQ hed hn
    hR0 hRS hperiod hmin hswap hagree

/-- **固定交换次数 d 后，周期 S ≤ qBr′ 的近机械循环周期有界（无条件）**。 -/
theorem near_mechanical_cycle_length_bounded_uncond (d : ℕ) :
    ∃ B : ℕ, ∀ (n S R a e : ℕ) (w : ℕ → Bool), S ≤ Logs23.qBr' → e ≤ d → 1 ≤ n → 0 < R →
      R < S → Function.minimalPeriod T n = S → (∀ t < S, n ≤ T^[t] n) →
      CyclicSwapChain S (mechanicalWord S R a) e w → (∀ t < S, w t = trajWord n t) → S ≤ B :=
  near_mechanical_cycle_length_bounded_upTo (by norm_num) (by norm_num) rhin14_upTo_qBr d

/-- **至多 1 次交换、周期 S ≤ qBr′ 的近机械循环只有平凡循环（无条件）**。 -/
theorem near_mechanical_one_swap_only_trivial_uncond {n S R a e : ℕ} {w : ℕ → Bool}
    (hSQ : S ≤ Logs23.qBr') (hed : e ≤ 1) (hn : 1 ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : n = 1 :=
  near_mechanical_one_swap_only_trivial_upTo rhin14_upTo_qBr hSQ hed hn hR0 hRS hperiod hmin hswap
    hagree

/-- **至多 6 次交换、周期 S ≤ qBr′ 的近机械循环只有平凡循环（无条件）**。 -/
theorem near_mechanical_six_swaps_only_trivial_uncond {n S R a e : ℕ} {w : ℕ → Bool}
    (hSQ : S ≤ Logs23.qBr') (hed : e ≤ 6) (hn : 1 ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : n = 1 :=
  near_mechanical_six_swaps_only_trivial_upTo rhin14_upTo_qBr hSQ hed hn hR0 hRS hperiod hmin
    hswap hagree

/-! ## 交换距离下界（`NearMechanicalDistance`） -/

/-- **`near_mechanical_swap_distance_lower` 的无条件版（S ≤ qBr′）**：
若周期为 S 的循环的奇偶串由机械串经 d 次循环相邻交换得到，则
min(n/4, √S/4, S/(120·log₂ S + 112)) < d + 1。 -/
theorem near_mechanical_swap_distance_lower_uncond {n S R a d : ℕ} {w : ℕ → Bool}
    (hSQ : S ≤ Logs23.qBr') (hn : 1 ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w) (hagree : ∀ t < S, w t = trajWord n t) :
    min ((n : ℝ) / 4) (min (√(S : ℝ) / 4) (S / (120 * logb 2 S + 112))) < (d : ℝ) + 1 :=
  near_mechanical_swap_distance_lower_upTo rhin14_upTo_qBr hSQ hn hR0 hRS hperiod hmin hswap
    hagree

/-- **`near_mechanical_swap_distance_sqrt` 的无条件版（2²⁰ ≤ S ≤ qBr′）**：
min(n/4, √S/4) < d + 1。 -/
theorem near_mechanical_swap_distance_sqrt_uncond {n S R a d : ℕ} {w : ℕ → Bool}
    (hSQ : S ≤ Logs23.qBr') (hn : 1 ≤ n) (hS : 2 ^ 20 ≤ S) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w) (hagree : ∀ t < S, w t = trajWord n t) :
    min ((n : ℝ) / 4) (√(S : ℝ) / 4) < (d : ℝ) + 1 :=
  near_mechanical_swap_distance_sqrt_upTo rhin14_upTo_qBr hSQ hn hS hR0 hRS hperiod hmin hswap
    hagree

/-! ## 旋转失配（`RotationMismatches`） -/

/-- `cycle_min_rotation_mismatch_rhin14_lower` 的无条件版：周期 S ≤ qBr′ 时不需要 Rhin 假设。 -/
theorem cycle_min_rotation_mismatch_rhin14_lower_uncond {n S : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hSQ : S ≤ Logs23.qBr') (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W) :
    (S : ℝ) / (2 * W + 15 * logb 2 S + logb 2 (4096 / 3) + 1) <
      minRotationMismatchCount S w :=
  cycle_min_rotation_mismatch_rhin14_lower_upTo rhin14_upTo_qBr hSQ hn hS hperiod hmin hagree
    hwidth

/-- `cycle_min_rotation_mismatch_log_lower` 的无条件版：周期 S ≤ qBr′ 时不需要 Rhin 假设。 -/
theorem cycle_min_rotation_mismatch_log_lower_uncond {n S : ℕ} {w : ℕ → Bool} {W₀ : ℝ}
    (hSQ : S ≤ Logs23.qBr') (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W₀) :
    (S : ℝ) / ((2 * W₀ + 28) * logb 2 S) < minRotationMismatchCount S w :=
  cycle_min_rotation_mismatch_log_lower_upTo rhin14_upTo_qBr hSQ hn hS hperiod hmin hagree hwidth

/-- **旋转失配数 ≤ B 且周期 S ≤ qBr′ 的循环满足 S < (3B(2W₀+28))²（无条件）**。 -/
theorem cycle_period_bounded_of_rotation_mismatches_uncond {n S B : ℕ} {w : ℕ → Bool} {W₀ : ℝ}
    (hSQ : S ≤ Logs23.qBr') (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W₀)
    (hm : minRotationMismatchCount S w ≤ B) :
    (S : ℝ) < (3 * B * (2 * W₀ + 28)) ^ 2 :=
  cycle_period_bounded_of_rotation_mismatches_upTo rhin14_upTo_qBr hSQ hn hS hperiod hmin hagree
    hwidth hm

/-! ## 短窗口检验（`ShortCycleWindows`） -/

/-- `cycle_check_short_windows_of_width` 的无条件版：周期 S ≤ qBr′ 时不需要 Rhin 假设。 -/
theorem cycle_check_short_windows_of_width_uncond {n S L : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hSQ : S ≤ Logs23.qBr') (hn : 1 ≤ n) (hS : 1 < S) (hL : 0 < L)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W)
    (hsize : 2 * W + 15 * logb 2 S + logb 2 (4096 / 3) < L) :
    checkCyclicWindowOrbit S L w = true :=
  cycle_check_short_windows_of_width_upTo rhin14_upTo_qBr hSQ hn hS hL hperiod hmin hagree hwidth
    hsize

/-- `cycle_check_short_windows_of_nat_width` 的无条件版：周期 S ≤ qBr′ 时不需要 Rhin 假设。 -/
theorem cycle_check_short_windows_of_nat_width_uncond {n S B : ℕ} {w : ℕ → Bool}
    (hSQ : S ≤ Logs23.qBr') (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ B) :
    checkCyclicWindowOrbit S (shortCycleWindowLength B S) w = true :=
  cycle_check_short_windows_of_nat_width_upTo rhin14_upTo_qBr hSQ hn hS hperiod hmin hagree hwidth

end Collatz
