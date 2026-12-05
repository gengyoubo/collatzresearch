import CollatzLean.NearMechanicalCycle

/-! # 接近机械词的可执行有限验证 -/

namespace Collatz

open Real

private theorem linear_log_dyadic_lt {S K A D q : ℕ} (hS0 : 0 < S) (hK : 0 < K)
    (hcert : K * (A * (q + 1) + D) ≤ 2 ^ q)
    (hmain : (S : ℝ) / K < A * logb 2 S + D) :
    S < min (2 ^ q) (K * (A * q + D)) := by
  have hdyadic : S < 2 ^ q := by
    by_contra! hS
    let k := Nat.log 2 S
    have hk : q ≤ k := Nat.le_log_of_pow_le (by omega : 1 < 2) hS
    have hd : ∀ l : ℕ, q ≤ l → K * (A * (l + 1) + D) ≤ 2 ^ l := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => exact hcert
      | succ l _ ih =>
        have hstep : K * A ≤ K * (A * (l + 1) + D) := by
          apply Nat.mul_le_mul_left
          calc
            A = A * 1 := by simp
            _ ≤ A * (l + 1) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ _ := Nat.le_add_right _ _
        rw [pow_succ]
        calc
          K * (A * (l + 1 + 1) + D) = K * (A * (l + 1) + D) + K * A := by ring
          _ ≤ 2 ^ l + 2 ^ l := Nat.add_le_add ih (hstep.trans ih)
          _ = 2 ^ l * 2 := by omega
    have hpos : 0 < S := lt_of_lt_of_le (by positivity) hS
    have hlog : logb 2 S ≤ (k : ℝ) + 1 := by
      have hpow : (S : ℝ) < (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) S
      have hl := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hpos) hpow
      rw [logb_pow, logb_self_eq_one (by norm_num), mul_one, Nat.cast_add,
        Nat.cast_one] at hl
      exact hl.le
    have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have hl : (S : ℝ) < (K : ℝ) * (A * ((k : ℝ) + 1) + D) := by
      rw [mul_comm (K : ℝ)]
      exact (div_lt_iff₀ (by exact_mod_cast hK)).mp
        (hmain.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left hlog hA) _))
    have hc : (K : ℝ) * (A * ((k : ℝ) + 1) + D) ≤ S := by
      exact_mod_cast (hd k hk).trans (Nat.pow_log_le_self 2 hpos.ne')
    exact (hl.not_ge hc)
  apply lt_min hdyadic
  have hpow : (S : ℝ) < (2 : ℝ) ^ q := by exact_mod_cast hdyadic
  have hlog := logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hS0) hpow
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hright := add_le_add_left (mul_le_mul_of_nonneg_left hlog.le hA) (D : ℝ)
  have hlt := (div_lt_iff₀ (show (0 : ℝ) < K by exact_mod_cast hK)).mp (hmain.trans_le hright)
  rw [mul_comm] at hlt
  exact_mod_cast hlt

private theorem logb_two_three_le_two : logb 2 3 ≤ 2 := by
  have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3) (show (3 : ℝ) ≤ 2 ^ (2 : ℕ) by norm_num)
  simpa only [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Nat.cast_ofNat] using h

/-- 将线性与对数的比较放宽到整数系数，便于给出显式长度或交换次数的界。 -/
theorem near_mechanical_cycle_linear_log_integer_upTo {C μ : ℝ} {K d A b : ℕ}
    (hRhin : RhinBoundUpTo C μ K) (hC : 1 / (2 : ℝ) ^ b ≤ C) (hμ : μ + 1 ≤ A)
    {n S R a e : ℕ} {w : ℕ → Bool} (hSK : S ≤ K) (hed : e ≤ d) (hn : 4 * (d + 1) ≤ n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    (S : ℝ) / (4 * ((d : ℝ) + 1)) <
      A * logb 2 S + (2 * ((d : ℝ) + 1) + 2 + b) := by
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  have he : (e : ℝ) ≤ d := by exact_mod_cast hed
  have hnR : (4 : ℝ) * ((d : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have hlog2 : (2 : ℝ) < 3 * log 2 := by linarith only [Real.log_two_gt_d9]
  have hminE : 8 * ((e : ℝ) + 1) / (3 * log 2) ≤ n := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      8 * ((e : ℝ) + 1) ≤ (4 * ((d : ℝ) + 1)) * 2 := by linarith
      _ ≤ (n : ℝ) * 2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  have hmain := near_mechanical_cycle_linear_log_upTo hCpos hRhin hSK (by omega) hR0 hRS
    hperiod hmin hswap hagree hminE
  have hleft : (S : ℝ) / (4 * ((d : ℝ) + 1)) ≤ (S : ℝ) / (4 * ((e : ℝ) + 1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hlogS : 0 ≤ logb 2 S := logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ S by omega))
  have hμlog := mul_le_mul_of_nonneg_right hμ hlogS
  have hα := logb_two_three_le_two
  have hlogC : -(b : ℝ) ≤ logb 2 (3 * C) := by
    have hh : 1 / (2 : ℝ) ^ b ≤ 3 * C := hC.trans (by linarith)
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hh
    rw [one_div, logb_inv, logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    exact h
  have hright : ((e : ℝ) + 1) * logb 2 3 ≤ 2 * ((d : ℝ) + 1) := by
    calc
      _ ≤ ((e : ℝ) + 1) * 2 := mul_le_mul_of_nonneg_left hα (by positivity)
      _ ≤ _ := by linarith
  linarith only [hleft.trans_lt hmain, hμlog, hlogC, hright]
/-- 完整 Rhin 假设的版本（`near_mechanical_cycle_linear_log_integer_upTo` 取 K = S）。 -/
theorem near_mechanical_cycle_linear_log_integer {C μ : ℝ} {d A b : ℕ}
    (hRhin : RhinBound C μ) (hC : 1 / (2 : ℝ) ^ b ≤ C) (hμ : μ + 1 ≤ A)
    {n S R a e : ℕ} {w : ℕ → Bool} (hed : e ≤ d) (hn : 4 * (d + 1) ≤ n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    (S : ℝ) / (4 * ((d : ℝ) + 1)) <
      A * logb 2 S + (2 * ((d : ℝ) + 1) + 2 + b) :=
  near_mechanical_cycle_linear_log_integer_upTo (hRhin.upTo S) hC hμ le_rfl hed hn hR0 hRS hperiod
    hmin hswap hagree


/-- 长度上界的证书只需检查一个自然数不等式。d 是交换次数的上限。
得到二次幂上界后，将 q 代回对数项可以再收紧一次。 -/
theorem near_mechanical_cycle_length_lt_dyadic_upTo {C μ : ℝ} {K d A b q : ℕ}
    (hRhin : RhinBoundUpTo C μ K) (hC : 1 / (2 : ℝ) ^ b ≤ C) (hμ : μ + 1 ≤ A)
    (hcert : (4 * (d + 1)) * (A * (q + 1) + (2 * (d + 1) + 2 + b)) ≤ 2 ^ q)
    {n S R a e : ℕ} {w : ℕ → Bool} (hSK : S ≤ K) (hed : e ≤ d) (hn : 4 * (d + 1) ≤ n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    S < min (2 ^ q) ((4 * (d + 1)) * (A * q + (2 * (d + 1) + 2 + b))) := by
  have h := near_mechanical_cycle_linear_log_integer_upTo hRhin hC hμ
    hSK hed hn hR0 hRS hperiod hmin hswap hagree
  apply linear_log_dyadic_lt (by omega : 0 < S) (by omega : 0 < 4 * (d + 1)) hcert
  push_cast
  exact h
/-- 完整 Rhin 假设的版本（`near_mechanical_cycle_length_lt_dyadic_upTo` 取 K = S）。 -/
theorem near_mechanical_cycle_length_lt_dyadic {C μ : ℝ} {d A b q : ℕ}
    (hRhin : RhinBound C μ) (hC : 1 / (2 : ℝ) ^ b ≤ C) (hμ : μ + 1 ≤ A)
    (hcert : (4 * (d + 1)) * (A * (q + 1) + (2 * (d + 1) + 2 + b)) ≤ 2 ^ q)
    {n S R a e : ℕ} {w : ℕ → Bool} (hed : e ≤ d) (hn : 4 * (d + 1) ≤ n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    S < min (2 ^ q) ((4 * (d + 1)) * (A * q + (2 * (d + 1) + 2 + b))) :=
  near_mechanical_cycle_length_lt_dyadic_upTo (hRhin.upTo S) hC hμ hcert le_rfl hed hn hR0 hRS
    hperiod hmin hswap hagree


private def dropsBelowWithin (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | h + 1, x => decide (x < n) || dropsBelowWithin n h (T x)

private theorem dropsBelowWithin_spec {n h x : ℕ} (hc : dropsBelowWithin n h x = true) :
    ∃ t ≤ h, T^[t] x < n := by
  induction h generalizing x with
  | zero => exact ⟨0, le_rfl, of_decide_eq_true hc⟩
  | succ h ih =>
    rcases Bool.or_eq_true_iff.mp hc with hsmall | hnext
    · exact ⟨0, Nat.zero_le _, of_decide_eq_true hsmall⟩
    · obtain ⟨t, ht, hl⟩ := ih hnext
      exact ⟨t + 1, Nat.succ_le_succ ht, by simpa only [Function.iterate_succ_apply] using hl⟩

/-- 在 H 步内逐个检查 2 到 M 的初值降到自身以下。用分块计算限制归约深度。 -/
def checkSmallCycleMinima (M H : ℕ) : Bool :=
  (List.range ((M + 255) / 256)).all fun block =>
    (List.range (min 256 (M - block * 256))).all fun offset =>
      let n := block * 256 + offset + 1
      decide (n = 1) || dropsBelowWithin n H n

theorem reaches_one_of_checkSmallCycleMinima {M H n : ℕ}
    (hcheck : checkSmallCycleMinima M H = true) (hn : 1 ≤ n) (hnM : n ≤ M) :
    TReachesOne n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    let block := (n - 1) / 256
    let offset := (n - 1) % 256
    have he : block * 256 + offset + 1 = n := by
      dsimp only [block, offset]
      omega
    have hb : block ∈ List.range ((M + 255) / 256) := by
      apply List.mem_range.mpr
      dsimp only [block]
      omega
    have ho : offset ∈ List.range (min 256 (M - block * 256)) := by
      apply List.mem_range.mpr
      have hlt : offset < 256 := Nat.mod_lt _ (by decide)
      omega
    have hpart := List.all_eq_true.mp (List.all_eq_true.mp hcheck block hb) offset ho
    simp only [he, h1, decide_false, Bool.false_or] at hpart
    obtain ⟨t, _, ht⟩ := dropsBelowWithin_spec hpart
    have htpos : 1 ≤ T^[t] n := by
      exact T_iter_pos hn t
    obtain ⟨u, hu⟩ := ih (T^[t] n) ht htpos (ht.le.trans hnM)
    exact ⟨u + t, by rwa [Function.iterate_add_apply]⟩

private theorem cycle_min_eq_one_of_reaches {n S : ℕ} (hn : 1 ≤ n) (hS : 0 < S)
    (hper : T^[S] n = n) (hmin : ∀ t < S, n ≤ T^[t] n) (hreach : TReachesOne n) : n = 1 := by
  have hp : Function.Periodic (fun t => T^[t] n) S := by
    intro t
    change T^[t + S] n = T^[t] n
    rw [Function.iterate_add_apply, hper]
  obtain ⟨t, ht⟩ := hreach
  have hh := hmin (t % S) (Nat.mod_lt _ hS)
  have he := hp.map_mod_nat t
  change T^[t % S] n = T^[t] n at he
  rw [he] at hh
  omega

/-- 小最小元素通过有限检查排除后，二次幂上界适用于所有非平凡候选。 -/
theorem near_mechanical_cycle_length_lt_of_check_upTo {C μ : ℝ} {K d A b q H : ℕ}
    (hRhin : RhinBoundUpTo C μ K) (hC : 1 / (2 : ℝ) ^ b ≤ C) (hμ : μ + 1 ≤ A)
    (hcert : (4 * (d + 1)) * (A * (q + 1) + (2 * (d + 1) + 2 + b)) ≤ 2 ^ q)
    (hcheck : checkSmallCycleMinima (4 * (d + 1)) H = true)
    {n S R a e : ℕ} {w : ℕ → Bool} (hSK : S ≤ K) (hed : e ≤ d) (hn : 1 < n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    S < min (2 ^ q) ((4 * (d + 1)) * (A * q + (2 * (d + 1) + 2 + b))) := by
  have hper : T^[S] n = n := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
  have hnlarge : 4 * (d + 1) ≤ n := by
    by_contra! hsmall
    have hreach := reaches_one_of_checkSmallCycleMinima hcheck (by omega) hsmall.le
    have := cycle_min_eq_one_of_reaches (by omega) (by omega) hper hmin hreach
    omega
  exact near_mechanical_cycle_length_lt_dyadic_upTo hRhin hC hμ hcert hSK hed hnlarge
    hR0 hRS hperiod hmin hswap hagree
/-- 完整 Rhin 假设的版本（`near_mechanical_cycle_length_lt_of_check_upTo` 取 K = S）。 -/
theorem near_mechanical_cycle_length_lt_of_check {C μ : ℝ} {d A b q H : ℕ}
    (hRhin : RhinBound C μ) (hC : 1 / (2 : ℝ) ^ b ≤ C) (hμ : μ + 1 ≤ A)
    (hcert : (4 * (d + 1)) * (A * (q + 1) + (2 * (d + 1) + 2 + b)) ≤ 2 ^ q)
    (hcheck : checkSmallCycleMinima (4 * (d + 1)) H = true)
    {n S R a e : ℕ} {w : ℕ → Bool} (hed : e ≤ d) (hn : 1 < n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    S < min (2 ^ q) ((4 * (d + 1)) * (A * q + (2 * (d + 1) + 2 + b))) :=
  near_mechanical_cycle_length_lt_of_check_upTo (hRhin.upTo S) hC hμ hcert hcheck le_rfl hed hn hR0
    hRS hperiod hmin hswap hagree


private def swapWords (S : ℕ) : ℕ → (ℕ → Bool) → List (ℕ → Bool)
  | 0, w => [w]
  | e + 1, w =>
    let prev := swapWords S e w
    (List.range S).flatMap fun p =>
      prev.map fun v t => v (Equiv.swap p ((p + 1) % S) t)

private theorem mem_swapWords {S e : ℕ} {base w : ℕ → Bool}
    (h : CyclicSwapChain S base e w) : w ∈ swapWords S e base := by
  induction h with
  | base => simp [swapWords]
  | swap h p hp ih =>
    exact List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, List.mem_map.mpr ⟨_, ih, rfl⟩⟩

private theorem mechanicalWord_mod_intercept (S R a : ℕ) :
    mechanicalWord S R (a % S) = mechanicalWord S R a := by
  funext t
  simp only [mechanicalWord, Nat.add_mod_mod]

/-- 逐个检验长度 B 以下的周期候选。若 n ≥ M，循环必须满足整数形式的斜率筛。
通过斜率筛的串用 D ∣ c 和 c/D ≥ M 检查。 -/
def checkNearMechanicalWords (B M d : ℕ) : Bool :=
  (List.range B).all fun S =>
    let pow2 := 2 ^ S
    let last := Nat.log 3 (pow2 - 1)
    ((List.range last).map (· + 1)).all fun R =>
      if pow2 * M ^ R ≤ (3 * M + 1) ^ R then
        let D := pow2 - 3 ^ R
        (List.range S).all fun a =>
          (List.range (d + 1)).all fun e =>
            (swapWords S e (mechanicalWord S R a)).all fun w =>
              let c := wRem w S
              decide (¬ D ∣ c ∨ c / D < M)
      else true

/-- 检查器覆盖任意截距、任意交换次数 e ≤ d，以及首周期与候选串相同的真实轨道。 -/
theorem no_near_mechanical_cycle_of_checkWords {B M d : ℕ}
    (hcheck : checkNearMechanicalWords B M d = true)
    {n S R a e : ℕ} {w : ℕ → Bool} (hed : e ≤ d) (hn : 1 ≤ n) (hnM : M ≤ n)
    (hS : S < B) (hR0 : 0 < R) (hRS : R < S) (hper : T^[S] n = n)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : False := by
  have hcongr := w_congr hagree
  have hcount := (cyclic_swap_chain_wOdd hswap).trans (mechanical_word_wOdd hRS a)
  have htraj : wOdd (trajWord n) S = R := hcongr.1.symm.trans hcount
  have hslope := cycle_min_bound hn hper fun t ht => hnM.trans (hmin t ht)
  rw [← wOdd_trajWord, htraj] at hslope
  obtain ⟨hpow, hd, hratio⟩ := (periodic_iff_word hn (by omega)).mp hper
  rw [htraj] at hpow hd hratio
  have hlast : R ≤ Nat.log 3 (2 ^ S - 1) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  unfold checkNearMechanicalWords at hcheck
  have h₁ := List.all_eq_true.mp hcheck S (List.mem_range.mpr hS)
  have hmem : R ∈ (List.range (Nat.log 3 (2 ^ S - 1))).map (· + 1) :=
    List.mem_map.mpr ⟨R - 1, List.mem_range.mpr (by omega), by omega⟩
  have h₂ := List.all_eq_true.mp h₁ R hmem
  simp only [ite_eq_left hslope] at h₂
  have h₃ := List.all_eq_true.mp h₂ (a % S) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have h₄ := List.all_eq_true.mp h₃ e (List.mem_range.mpr (by omega))
  have hswap' : CyclicSwapChain S (mechanicalWord S R (a % S)) e w := by
    rwa [mechanicalWord_mod_intercept]
  have bad := of_decide_eq_true (List.all_eq_true.mp h₄ w (mem_swapWords hswap'))
  rw [hcongr.2, hratio] at bad
  exact bad.elim (fun h => h hd) (fun h => (Nat.not_lt_of_ge hnM) h)

/-- 两张检查证书闭合固定交换次数的验证。M 可独立于长度定理中的最低门槛选取。 -/
theorem near_mechanical_finite_verification_upTo {C μ : ℝ} {K d A b q M H : ℕ}
    (hRhin : RhinBoundUpTo C μ K) (hC : 1 / (2 : ℝ) ^ b ≤ C) (hμ : μ + 1 ≤ A)
    (hcert : (4 * (d + 1)) * (A * (q + 1) + (2 * (d + 1) + 2 + b)) ≤ 2 ^ q)
    (hM : 4 * (d + 1) ≤ M) (hsmall : checkSmallCycleMinima M H = true)
    (hwords : checkNearMechanicalWords
      (min (2 ^ q) ((4 * (d + 1)) * (A * q + (2 * (d + 1) + 2 + b)))) M d = true)
    {n S R a e : ℕ} {w : ℕ → Bool} (hSK : S ≤ K) (hed : e ≤ d) (hn : 1 < n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : False := by
  have hper : T^[S] n = n := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
  have hnM : M ≤ n := by
    by_contra! hlt
    have := cycle_min_eq_one_of_reaches (by omega) (by omega) hper hmin
      (reaches_one_of_checkSmallCycleMinima hsmall (by omega) hlt.le)
    omega
  have hB := near_mechanical_cycle_length_lt_dyadic_upTo hRhin hC hμ hcert hSK hed (hM.trans hnM)
    hR0 hRS hperiod hmin hswap hagree
  exact no_near_mechanical_cycle_of_checkWords hwords hed (by omega) hnM hB hR0 hRS
    hper hmin hswap hagree
/-- 完整 Rhin 假设的版本（`near_mechanical_finite_verification_upTo` 取 K = S）。 -/
theorem near_mechanical_finite_verification {C μ : ℝ} {d A b q M H : ℕ}
    (hRhin : RhinBound C μ) (hC : 1 / (2 : ℝ) ^ b ≤ C) (hμ : μ + 1 ≤ A)
    (hcert : (4 * (d + 1)) * (A * (q + 1) + (2 * (d + 1) + 2 + b)) ≤ 2 ^ q)
    (hM : 4 * (d + 1) ≤ M) (hsmall : checkSmallCycleMinima M H = true)
    (hwords : checkNearMechanicalWords
      (min (2 ^ q) ((4 * (d + 1)) * (A * q + (2 * (d + 1) + 2 + b)))) M d = true)
    {n S R a e : ℕ} {w : ℕ → Bool} (hed : e ≤ d) (hn : 1 < n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : False :=
  near_mechanical_finite_verification_upTo (hRhin.upTo S) hC hμ hcert hM hsmall hwords le_rfl hed hn
    hR0 hRS hperiod hmin hswap hagree


/-- 两个行列式为 1 的有理斜率界给出长度下界。假设只需比较整数幂。 -/
theorem cycle_length_ge_of_farey {M a b c d n S : ℕ} (hM : 0 < M)
    (hdet : c * b = a * d + 1) (hl : (3 * M + 1) ^ a < 2 ^ b * M ^ a)
    (hu : 2 ^ d < 3 ^ c)
    (hnM : M ≤ n) (hS : 1 ≤ S) (hper : T^[S] n = n)
    (hmin : ∀ t < S, n ≤ T^[t] n) : b + d ≤ S := by
  let R := oddCount S n
  let Q : ℝ := (3 * M + 1) / M
  have hn : 1 ≤ n := hM.trans_le hnM
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hQ : 1 < Q := by
    dsimp only [Q]
    exact (lt_div_iff₀ hm).mpr (by linarith)
  have hmain : (2 : ℝ) ^ S ≤ Q ^ R := by
    unfold Q
    rw [div_pow]
    exact (le_div_iff₀ (by positivity)).mpr
      (by exact_mod_cast cycle_min_bound hn hper (fun t ht => hnM.trans (hmin t ht)))
  have hlow : Q ^ a < (2 : ℝ) ^ b := by
    unfold Q
    rw [div_pow]
    exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast hl)
  have hhigh : (2 : ℝ) ^ d < 3 ^ c := by exact_mod_cast hu
  have hperPow : (3 : ℝ) ^ R < 2 ^ S := by exact_mod_cast cycle_pow_lt hn hS hper
  have hmajor := log_le_log (by positivity) hmain
  have hlo := log_lt_log (by positivity : 0 < Q ^ a) hlow
  have hhi := log_lt_log (by positivity) hhigh
  have hpp := log_lt_log (by positivity) hperPow
  simp only [log_pow] at hmajor hlo hhi hpp
  have hbr : a * S < b * R := by
    by_contra! h
    have hh : (b : ℝ) * R ≤ (a : ℝ) * S := by exact_mod_cast h
    have hQlog := (log_pos hQ).le
    have h := calc
      (b : ℝ) * ((S : ℝ) * log 2) ≤ (b : ℝ) * (R * log Q) :=
        mul_le_mul_of_nonneg_left hmajor (by positivity)
      _ ≤ ((a : ℝ) * S) * log Q := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh hQlog
      _ < (S : ℝ) * ((b : ℝ) * log 2) := by
        rw [mul_comm (a : ℝ) S, mul_assoc]
        exact mul_lt_mul_of_pos_left hlo hs
    linarith only [h]
  have hdr : d * R < c * S := by
    by_contra! h
    have hh : (c : ℝ) * S ≤ (d : ℝ) * R := by exact_mod_cast h
    have h₃ := (log_pos (by norm_num : (1 : ℝ) < 3)).le
    have h := calc
      (S : ℝ) * ((d : ℝ) * log 2) < (S : ℝ) * ((c : ℝ) * log 3) :=
        mul_lt_mul_of_pos_left hhi hs
      _ ≤ ((d : ℝ) * R) * log 3 := by
        rw [← mul_assoc, mul_comm (S : ℝ) c]
        exact mul_le_mul_of_nonneg_right hh h₃
      _ ≤ (d : ℝ) * ((S : ℝ) * log 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpp.le (by positivity)
    linarith only [h]
  have hloI : (a : ℤ) * S < b * R := by exact_mod_cast hbr
  have hhiI : (d : ℤ) * R < c * S := by exact_mod_cast hdr
  have hdetI : (c : ℤ) * b = (a : ℤ) * d + 1 := by exact_mod_cast hdet
  have hsI : (b : ℤ) * ((c : ℤ) * S - d * R) + (d : ℤ) * ((b : ℤ) * R - a * S) = S := by
    calc
      _ = ((c : ℤ) * b - a * d) * S := by ring
      _ = _ := by rw [hdetI]; ring
  have hbound : (b : ℤ) + d ≤ S := by
    rw [← hsI]
    simpa only [mul_one] using add_le_add
      (mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ c * S - d * R by omega) (Int.natCast_nonneg b))
      (mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ b * R - a * S by omega) (Int.natCast_nonneg d))
  exact_mod_cast hbound

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkedMinima1200 : checkSmallCycleMinima 1200 81 = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 2048 in
/-- 在给定的 Rhin 型下界下，零次或一次循环邻位交换产生的机械词只可能对应平凡循环。 -/
theorem near_mechanical_one_swap_only_trivial_upTo {K : ℕ} (hRhin : RhinBoundUpTo (1 / 4096) 14 K)
    {n S R a e : ℕ} {w : ℕ → Bool} (hSK : S ≤ K) (hed : e ≤ 1) (hn : 1 ≤ n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : n = 1 := by
  by_contra hne
  have hS : 1 ≤ S := by omega
  have hper : T^[S] n = n := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
  have hnlarge : 1200 ≤ n := by
    by_contra! hlt
    exact hne (cycle_min_eq_one_of_reaches hn hS hper hmin
      (reaches_one_of_checkSmallCycleMinima checkedMinima1200 hn hlt.le))
  have hB : S < 1464 :=
    near_mechanical_cycle_length_lt_dyadic_upTo (b := 12) (A := 15) (q := 11) hRhin
      (by norm_num) (by norm_num) (by decide) hSK hed (by omega) hR0 hRS hperiod hmin hswap hagree
  have hSlower : 149 ≤ S := cycle_length_ge_of_farey (M := 1200) (a := 41) (b := 65)
    (c := 53) (d := 84) (by decide) (by decide) (by decide) (by decide) hnlarge hS hper hmin
  have hnupper : n < 100000 := by
    by_contra! hlt
    have h := cycle_length_ge_of_farey (M := 100000) (a := 306) (b := 485)
      (c := 665) (d := 1054) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      hlt hS hper hmin
    omega
  obtain ⟨_, _, hnecessary⟩ :=
    near_mechanical_cycle_necessary hn hR0 hRS hperiod hmin hswap hagree
  have hcount : oddCount S n = R :=
    (wOdd_trajWord n S).symm.trans ((w_congr hagree).1.symm.trans
      ((cyclic_swap_chain_wOdd hswap).trans (mechanical_word_wOdd hRS a)))
  have hδ := cycle_log_bound hn hper hmin hn
  rw [hcount, ← cycleDefect_mul_log] at hδ
  have hδbound : cycleDefect S R ≤ 1 := by
    have hr : (R : ℝ) ≤ 1464 := by exact_mod_cast (show R ≤ 1464 by omega)
    have hnr : (1200 : ℝ) ≤ n := by exact_mod_cast hnlarge
    have hhalf : (R : ℝ) / (3 * n) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hlog : (1 : ℝ) / 2 < log 2 := by linarith only [Real.log_two_gt_d9]
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < log 2 by positivity)
    linarith only [hh, hδ.trans hhalf, hlog]
  have hlogn : logb 2 n ≤ 17 := by
    have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < n)
      (show (n : ℝ) < (2 : ℝ) ^ (17 : ℕ) by exact_mod_cast (show n < 2 ^ 17 by omega))
    rw [logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    exact h.le
  have hα : ((e : ℝ) + 1) * logb 2 3 ≤ 4 := by
    have he : (e : ℝ) ≤ 1 := by exact_mod_cast hed
    have h := mul_le_mul_of_nonneg_left logb_two_three_le_two (show (0 : ℝ) ≤ e + 1 by positivity)
    linarith only [h, he]
  have hF : (31 : ℝ) ≤ (↑(S / (2 * e + 2) - 1) : ℝ) := by
    have hlen : 32 ≤ S / (2 * e + 2) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact_mod_cast (show 31 ≤ S / (2 * e + 2) - 1 by omega)
  change (↑(S / (2 * e + 2) - 1) : ℝ) <
    2 * cycleDefect S R + ((e : ℝ) + 1) * logb 2 3 + logb 2 n at hnecessary
  linarith only [hnecessary, hδbound, hlogn, hα, hF]
/-- 完整 Rhin 假设的版本（`near_mechanical_one_swap_only_trivial_upTo` 取 K = S）。 -/
theorem near_mechanical_one_swap_only_trivial (hRhin : RhinBound (1 / 4096) 14)
    {n S R a e : ℕ} {w : ℕ → Bool} (hed : e ≤ 1) (hn : 1 ≤ n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : n = 1 :=
  near_mechanical_one_swap_only_trivial_upTo (hRhin.upTo S) le_rfl hed hn hR0 hRS hperiod hmin hswap
    hagree


set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkedMinima16384 : checkSmallCycleMinima 16384 105 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option exponentiation.threshold 6000 in
/-- 在同一 Rhin 型假设下排除至多六次循环相邻交换的非平凡循环。 -/
theorem near_mechanical_six_swaps_only_trivial_upTo {K : ℕ} (hRhin : RhinBoundUpTo (1 / 4096) 14 K)
    {n S R a e : ℕ} {w : ℕ → Bool} (hSK : S ≤ K) (hed : e ≤ 6) (hn : 1 ≤ n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : n = 1 := by
  by_contra hne
  have hS : 1 ≤ S := by omega
  have hper : T^[S] n = n := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
  have hnlarge : 16384 ≤ n := by
    by_contra! hlt
    exact hne (cycle_min_eq_one_of_reaches hn hS hper hmin
      (reaches_one_of_checkSmallCycleMinima checkedMinima16384 hn hlt.le))
  have hB : S < 6244 :=
    near_mechanical_cycle_length_lt_dyadic_upTo (b := 12) (A := 15) (q := 13) hRhin
      (by norm_num) (by norm_num) (by decide) hSK hed (by omega) hR0 hRS hperiod hmin hswap hagree
  have hSlower : 401 ≤ S := cycle_length_ge_of_farey (M := 16384) (a := 200) (b := 317)
    (c := 53) (d := 84) (by decide) (by decide) (by decide) (by decide) hnlarge hS hper hmin
  obtain ⟨_, _, hnecessary⟩ :=
    near_mechanical_cycle_necessary hn hR0 hRS hperiod hmin hswap hagree
  have hcount : oddCount S n = R :=
    (wOdd_trajWord n S).symm.trans ((w_congr hagree).1.symm.trans
      ((cyclic_swap_chain_wOdd hswap).trans (mechanical_word_wOdd hRS a)))
  have hδ := cycle_log_bound hn hper hmin hn
  rw [hcount, ← cycleDefect_mul_log] at hδ
  have hδbound : cycleDefect S R ≤ 1 / 4 := by
    have hr : (2 : ℝ) * R ≤ n := by exact_mod_cast (show 2 * R ≤ n by omega)
    have hsixth : (R : ℝ) / (3 * n) ≤ 1 / 6 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hlog : (2 : ℝ) / 3 < log 2 := by linarith only [Real.log_two_gt_d9]
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < log 2 by positivity)
    linarith only [hh, hδ.trans hsixth, hlog]
  have hlogn (k : ℕ) (hbound : n < 2 ^ k) : logb 2 n ≤ k := by
    have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < n)
      (show (n : ℝ) < (2 : ℝ) ^ k by exact_mod_cast hbound)
    rw [logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    exact h.le
  have hα : logb 2 3 ≤ 8 / 5 := by
    have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3 ^ (5 : ℕ))
      (show (3 : ℝ) ^ (5 : ℕ) < 2 ^ (8 : ℕ) by norm_num)
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    norm_num at h
    linarith
  have hwidth : ((e : ℝ) + 1) * logb 2 3 ≤ 56 / 5 := by
    have he : (e : ℝ) ≤ 6 := by exact_mod_cast hed
    have h := mul_le_mul_of_nonneg_left hα (show (0 : ℝ) ≤ e + 1 by positivity)
    linarith only [h, he]
  have hF (k : ℕ) (hbound : 14 * (k + 1) ≤ S) :
      (k : ℝ) ≤ (↑(S / (2 * e + 2) - 1) : ℝ) := by
    have hlen : k + 1 ≤ S / (2 * e + 2) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      calc
        (k + 1) * (2 * e + 2) ≤ (k + 1) * 14 := Nat.mul_le_mul_left _ (by omega)
        _ ≤ S := by rwa [Nat.mul_comm]
    exact_mod_cast (show k ≤ S / (2 * e + 2) - 1 by omega)
  change (↑(S / (2 * e + 2) - 1) : ℝ) <
    2 * cycleDefect S R + ((e : ℝ) + 1) * logb 2 3 + logb 2 n at hnecessary
  by_cases hsmall : S < 485
  · have hnupper : n < 2 ^ 15 := by
      by_contra! hlt
      have h := cycle_length_ge_of_farey (M := 2 ^ 15) (a := 253) (b := 401)
        (c := 53) (d := 84) (by decide) (by decide) (by decide +kernel) (by decide)
        hlt hS hper hmin
      omega
    have hlog : logb 2 n ≤ (15 : ℝ) := by
      simpa only [Nat.cast_ofNat] using hlogn 15 hnupper
    have hlen : (27 : ℝ) ≤ (↑(S / (2 * e + 2) - 1) : ℝ) := by
      simpa only [Nat.cast_ofNat] using hF 27 (by omega)
    linarith only [hnecessary, hδbound, hlog, hwidth, hlen]
  · have hnupper : n < 2 ^ 21 := by
      by_contra! hlt
      have h := cycle_length_ge_of_farey (M := 2 ^ 21) (a := 3631) (b := 5755)
        (c := 665) (d := 1054) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        hlt hS hper hmin
      omega
    have hlog : logb 2 n ≤ (21 : ℝ) := by
      simpa only [Nat.cast_ofNat] using hlogn 21 hnupper
    have hlen : (33 : ℝ) ≤ (↑(S / (2 * e + 2) - 1) : ℝ) := by
      simpa only [Nat.cast_ofNat] using hF 33 (by omega)
    linarith only [hnecessary, hδbound, hlog, hwidth, hlen]
/-- 完整 Rhin 假设的版本（`near_mechanical_six_swaps_only_trivial_upTo` 取 K = S）。 -/
theorem near_mechanical_six_swaps_only_trivial (hRhin : RhinBound (1 / 4096) 14)
    {n S R a e : ℕ} {w : ℕ → Bool} (hed : e ≤ 6) (hn : 1 ≤ n)
    (hR0 : 0 < R) (hRS : R < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hswap : CyclicSwapChain S (mechanicalWord S R a) e w)
    (hagree : ∀ t < S, w t = trajWord n t) : n = 1 :=
  near_mechanical_six_swaps_only_trivial_upTo (hRhin.upTo S) le_rfl hed hn hR0 hRS hperiod hmin hswap
    hagree


end Collatz
