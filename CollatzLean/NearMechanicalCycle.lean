import CollatzLean.NearMechanical

/-! # 接近机械词的整数循环长度上界 -/

namespace Collatz

open Real

/-- 合并映射的周期与奇数步数之间的对数差。 -/
noncomputable def cycleDefect (S R : ℕ) : ℝ := S - R * logb 2 3

theorem cycleDefect_mul_log (S R : ℕ) :
    cycleDefect S R * log 2 = (S : ℝ) * log 2 - R * log 3 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  unfold cycleDefect logb
  field_simp

/-- 正整数循环的对数差为正。 -/
theorem cycleDefect_pos {n S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S) (hper : T^[S] n = n) :
    0 < cycleDefect S (oddCount S n) := by
  have hpow : (3 : ℝ) ^ oddCount S n < 2 ^ S := by exact_mod_cast cycle_pow_lt hn hS hper
  have h := log_lt_log (by positivity) hpow
  rw [log_pow, log_pow] at h
  have hpos : 0 < cycleDefect S (oddCount S n) * log 2 := by
    rw [cycleDefect_mul_log]
    linarith
  exact pos_of_mul_pos_left hpos ((log_pos (by norm_num : (1 : ℝ) < 2)).le)

/-- 任意奇偶串的公共未来窗口和局部偏差宽度满足的循环必要条件。 -/
theorem cycle_word_window_necessary {n S i j L : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hn : 1 ≤ n) (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hi : i < S) (hj : j < S) (hne : i ≠ j) (hwindow : SharedCyclicWindow w S i j L)
    (hW : localRepeatWidth (wordDrift w) i j ≤ W) :
    let R := wOdd w S
    let δ := cycleDefect S R
    0 < δ ∧ (L : ℝ) < W + δ + logb 2 (R / (3 * δ * log 2)) ∧
      (L : ℝ) < W + δ + logb 2 n := by
  intro R δ
  have hS : 1 ≤ S := by omega
  have hper : T^[S] n = n := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
  have hcount : oddCount S n = R :=
    (wOdd_trajWord n S).symm.trans (w_congr hagree).1.symm
  have hdistinct : T^[i] n ≠ T^[j] n := fun he =>
    hne ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rwa [hperiod]) (by rwa [hperiod])).mp he)
  have hp : Function.Periodic (trajWord n) S := by
    intro t
    unfold trajWord
    rw [Function.iterate_add_apply, hper]
  have hfuture (t : ℕ) (ht : t < L) :
      T^[t] (T^[i] n) % 2 = T^[t] (T^[j] n) % 2 := by
    have he := hwindow t ht
    rw [hagree _ (Nat.mod_lt _ (by omega)), hagree _ (Nat.mod_lt _ (by omega)),
      hp.map_mod_nat, hp.map_mod_nat] at he
    have hb := congrArg bit he
    rw [bit_trajWord, bit_trajWord, Nat.add_comm i t, Nat.add_comm j t,
      Function.iterate_add_apply, Function.iterate_add_apply] at hb
    exact hb
  have hδ : 0 < δ := by
    change 0 < cycleDefect S (wOdd w S)
    simpa only [hcount] using cycleDefect_pos hn hS hper
  have hdef : -prefixDrift n S = δ := by
    dsimp only [δ, cycleDefect, prefixDrift]
    rw [hcount]
    ring
  let I : Finset ℕ := {0, i, j}
  let x := fun t => (T^[t] n : ℝ)
  have hiI : i ∈ I := by simp [I]
  have hjI : j ∈ I := by simp [I]
  have hIk (t : ℕ) (ht : t ∈ I) : t < S := by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> omega
  have hdrift (t : ℕ) (ht : t ∈ I) : wordDrift w t = prefixDrift n t := by
    have he := (w_congr (fun u hu => hagree u (hu.trans (hIk t ht)))).1
    simp [wordDrift, prefixDrift, he, wOdd_trajWord]
  have hwidth : localRepeatWidth (wordDrift w) i j = localRepeatWidth (prefixDrift n) i j := by
    have hI : I.Nonempty := ⟨0, by simp [I]⟩
    change I.sup' hI (wordDrift w) - I.inf' hI (wordDrift w) =
      I.sup' hI (prefixDrift n) - I.inf' hI (prefixDrift n)
    rw [Finset.sup'_congr hI rfl hdrift, Finset.inf'_congr hI rfl hdrift]
  rw [hwidth] at hW
  have hthreshold := cycle_local_repeat_lt_threshold (s := 0) hn hS hper hmin hi hj hdistinct hfuture
    (fun t ht => by omega)
  simp only [oddCount, Nat.cast_zero, zero_mul, add_zero, hcount, hdef] at hthreshold
  refine ⟨hδ, by linarith only [hthreshold, hW], ?_⟩
  have hinf : I.inf' ⟨i, hiI⟩ x = n := by
    apply le_antisymm
    · have h0I : 0 ∈ I := by simp [I]
      simpa only [x, Function.iterate_zero_apply] using (Finset.inf'_le x h0I)
    · apply Finset.le_inf'
      intro t ht
      change (n : ℝ) ≤ (T^[t] n : ℝ)
      exact_mod_cast hmin t (hIk t ht)
  have hspace := cycle_spacing_min_bound (s := 0) hS hper hn hiI hjI
    (fun t ht => (hIk t ht).le) hdistinct hfuture (fun t ht => by omega)
  simp only [oddCount, Nat.cast_zero, zero_mul, add_zero] at hspace
  change (2 : ℝ) ^ ((L : ℝ) - localRepeatWidth (prefixDrift n) i j + prefixDrift n S) <
    I.inf' ⟨i, hiI⟩ x at hspace
  rw [hinf] at hspace
  have hlog := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hspace
  have hsign : prefixDrift n S = -δ := by linarith only [hdef]
  rw [logb_rpow (by norm_num) (by norm_num), hsign] at hlog
  linarith only [hlog, hW]

/-- 候选串只要具有低失配旋转和有界的前缀偏差，就能检验其循环必要条件。
失配数严格小于 K 时，强制出现长度至少为 ⌊S/K⌋−1 的公共未来窗口。 -/
theorem cycle_word_rotation_mismatches_necessary {n S q K : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hn : 1 ≤ n) (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hagree : ∀ t < S, w t = trajWord n t) (hq0 : 0 < q) (hq : q < S)
    (hm : ((Finset.range S).filter fun t => w t ≠ w ((t + q) % S)).card < K)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W) :
    let R := wOdd w S
    let δ := cycleDefect S R
    let L := (↑(S / K - 1) : ℝ)
    0 < δ ∧ L < W + δ + logb 2 (R / (3 * δ * log 2)) ∧
      L < W + δ + logb 2 n := by
  obtain ⟨i, j, hi, hj, hne, hwindow⟩ := shared_window_of_rotation_mismatches hq0 hq hm
  exact cycle_word_window_necessary hn hperiod hmin hagree hi hj hne hwindow
    (localRepeatWidth_le_of_pairwise hi.le hj.le hwidth)

/-- 接近机械词的循环满足两个必要条件。第一个使用局部得分阈值，
第二个保留循环最小值，便于应用 Rhin 型上界。 -/
theorem near_mechanical_cycle_necessary {n S R a d : ℕ} {w : ℕ → Bool}
    (hn : 1 ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w)
    (hagree : ∀ t < S, w t = trajWord n t) :
    let F := (↑(S / (2 * d + 2) - 1) : ℝ)
    let δ := cycleDefect S R
    0 < δ ∧
      F < 2 * δ + ((d : ℝ) + 1) * logb 2 3 + logb 2 (R / (3 * δ * log 2)) ∧
      F < 2 * δ + ((d : ℝ) + 1) * logb 2 3 + logb 2 n := by
  intro F δ
  obtain ⟨hcount, i, j, hi, hj, hne, hwindow, hW⟩ :=
    near_mechanical_local_repeat hR0 hRS hswap
  obtain ⟨hδ, h1, h2⟩ := cycle_word_window_necessary hn hperiod hmin hagree hi hj hne hwindow hW
  simp only [hcount] at hδ h1 h2
  change 0 < δ at hδ
  have hδreal : 0 < (S : ℝ) - R * logb 2 3 := hδ
  rw [abs_of_pos hδreal] at h1 h2
  dsimp only [F, δ, cycleDefect] at h1 h2 ⊢
  exact ⟨hδ, by linarith only [h1], by linarith only [h2]⟩

private theorem window_lower_real (S d : ℕ) :
    (S : ℝ) / (2 * ((d : ℝ) + 1)) - 2 ≤ (↑(S / (2 * d + 2) - 1) : ℝ) := by
  let K := 2 * d + 2
  have hK : 0 < K := by dsimp only [K]; omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hratio : (S : ℝ) / K < (S / K : ℕ) + 1 := by
    apply (div_lt_iff₀ hKr).2
    have hd := Nat.mod_add_div S K
    have hm := Nat.mod_lt S hK
    have hlt : S < (S / K + 1) * K := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (S / K) K]
      omega
    exact_mod_cast hlt
  have hF : (↑(S / K) : ℝ) ≤ (↑(S / K - 1) : ℝ) + 1 := by
    exact_mod_cast (show S / K ≤ S / K - 1 + 1 by omega)
  have hKeq : (K : ℝ) = 2 * ((d : ℝ) + 1) := by dsimp only [K]; push_cast; ring
  rw [hKeq] at hratio
  change (S : ℝ) / (2 * ((d : ℝ) + 1)) - 2 ≤ (↑(S / K - 1) : ℝ)
  linarith

/-- 大于门槛的循环最小值给出线性与对数比较的不等式。 -/
theorem near_mechanical_cycle_linear_log_upTo {C μ : ℝ} {K : ℕ} (hC : 0 < C)
    (hRhin : RhinBoundUpTo C μ K)
    {n S R a d : ℕ} {w : ℕ → Bool} (hSK : S ≤ K) (hn : 1 ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hnlarge : 8 * ((d : ℝ) + 1) / (3 * log 2) ≤ n) :
    (S : ℝ) / (4 * ((d : ℝ) + 1)) <
      (μ + 1) * logb 2 S + ((d : ℝ) + 1) * logb 2 3 + 2 - logb 2 (3 * C) := by
  have hS : 1 ≤ S := by omega
  have hper : T^[S] n = n := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
  have hcount : oddCount S n = R := by
    exact (wOdd_trajWord n S).symm.trans ((w_congr hagree).1.symm.trans
      ((cyclic_swap_chain_wOdd hswap).trans (mechanical_word_wOdd hRS a)))
  obtain ⟨hδ, _, hF⟩ := near_mechanical_cycle_necessary hn hR0 hRS hperiod hmin hswap hagree
  have hln : 0 < log 2 := log_pos (by norm_num)
  have hRle : (R : ℝ) ≤ S := by exact_mod_cast hRS.le
  have hbound := cycle_log_bound hn hper hmin hn
  rw [hcount, ← cycleDefect_mul_log] at hbound
  have hδm : cycleDefect S R * log 2 * (3 * n) ≤ (S : ℝ) :=
    ((le_div_iff₀ (by positivity)).mp hbound).trans hRle
  have hlarge := (div_le_iff₀ (show 0 < 3 * log 2 by positivity)).mp hnlarge
  have hδtop : 2 * cycleDefect S R ≤ (S : ℝ) / (4 * ((d : ℝ) + 1)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      2 * cycleDefect S R * (4 * ((d : ℝ) + 1)) =
          cycleDefect S R * (8 * ((d : ℝ) + 1)) := by ring
      _ ≤ cycleDefect S R * ((n : ℝ) * (3 * log 2)) :=
        mul_le_mul_of_nonneg_left hlarge hδ.le
      _ = cycleDefect S R * log 2 * (3 * n) := by ring
      _ ≤ S := hδm
  have hlog := cycle_log_min_le_of_rhin_upTo hC hRhin hn hS hSK hper hmin
  have hwindow := window_lower_real S d
  have hsplit : (S : ℝ) / (2 * ((d : ℝ) + 1)) = 2 * ((S : ℝ) / (4 * ((d : ℝ) + 1))) := by
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    norm_num
  rw [hsplit] at hwindow
  linarith
/-- 完整 Rhin 假设的版本（`near_mechanical_cycle_linear_log_upTo` 取 K = S）。 -/
theorem near_mechanical_cycle_linear_log {C μ : ℝ} (hC : 0 < C) (hRhin : RhinBound C μ)
    {n S R a d : ℕ} {w : ℕ → Bool} (hn : 1 ≤ n) (hR0 : 0 < R) (hRS : R < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hswap : CyclicSwapChain S (mechanicalWord S R a) d w)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hnlarge : 8 * ((d : ℝ) + 1) / (3 * log 2) ≤ n) :
    (S : ℝ) / (4 * ((d : ℝ) + 1)) <
      (μ + 1) * logb 2 S + ((d : ℝ) + 1) * logb 2 3 + 2 - logb 2 (3 * C) :=
  near_mechanical_cycle_linear_log_upTo hC (hRhin.upTo S) le_rfl hn hR0 hRS hperiod hmin hswap
    hagree hnlarge


private theorem linear_log_nat_bounded {K A B : ℝ} (hK : 0 < K) (hA : 0 ≤ A) :
    ∃ N : ℕ, ∀ S : ℕ, 1 ≤ S → (S : ℝ) / K < A * logb 2 S + B → S ≤ N := by
  let M := 2 * A / log 2 + |B|
  refine ⟨⌈(K * M) ^ 2⌉₊, ?_⟩
  intro S hS hlt
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hSr : (0 : ℝ) ≤ S := by positivity
  have hroot1 : (1 : ℝ) ≤ √(S : ℝ) := Real.one_le_sqrt.mpr hS1
  have hroot : (0 : ℝ) < √(S : ℝ) := by linarith
  have hln : 0 < log 2 := log_pos (by norm_num)
  have hlog := log_le_rpow_div hSr (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← sqrt_eq_rpow] at hlog
  have hleft : A * logb 2 S ≤ (2 * A / log 2) * √(S : ℝ) := by
    unfold logb
    calc
      _ = (A / log 2) * log S := by ring
      _ ≤ (A / log 2) * (√(S : ℝ) / (1 / 2)) :=
        mul_le_mul_of_nonneg_left hlog (div_nonneg hA hln.le)
      _ = _ := by ring
  have hright : B ≤ |B| * √(S : ℝ) := by
    calc
      B ≤ |B| := le_abs_self _
      _ = |B| * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot1 (abs_nonneg _)
  have hupper : A * logb 2 S + B ≤ M * √(S : ℝ) := by
    dsimp only [M]
    rw [add_mul]
    exact add_le_add hleft hright
  have hquad := (div_lt_iff₀ hK).mp (hlt.trans_le hupper)
  have hsmall : √(S : ℝ) < K * M := by
    apply (mul_lt_mul_iff_left₀ hroot).mp
    calc
      √(S : ℝ) * √(S : ℝ) = S := mul_self_sqrt hSr
      _ < (M * √(S : ℝ)) * K := hquad
      _ = _ := by ring
  have hSq : (S : ℝ) ≤ (K * M) ^ 2 := by
    rw [← sq_sqrt hSr]
    exact pow_le_pow_left₀ hroot.le hsmall.le 2
  exact_mod_cast hSq.trans (Nat.le_ceil _)

/-- 固定交换次数上限 d 后，Rhin 型假设给出所有此类正整数循环的最小周期上界。
最小元素低于门槛的情形由有限集合中的最小周期最大值处理。 -/
theorem near_mechanical_cycle_length_bounded {C μ : ℝ} (hC : 0 < C) (hμ : 0 ≤ μ)
    (hRhin : RhinBound C μ) (d : ℕ) :
    ∃ B : ℕ, ∀ (n S R a e : ℕ) (w : ℕ → Bool), e ≤ d → 1 ≤ n → 0 < R → R < S →
      Function.minimalPeriod T n = S → (∀ t < S, n ≤ T^[t] n) →
      CyclicSwapChain S (mechanicalWord S R a) e w → (∀ t < S, w t = trajWord n t) → S ≤ B := by
  let K : ℝ := 4 * ((d : ℝ) + 1)
  let D : ℝ := ((d : ℝ) + 1) * logb 2 3 + 2 - logb 2 (3 * C)
  obtain ⟨Blarge, hBlarge⟩ := linear_log_nat_bounded (K := K) (A := μ + 1) (B := D)
    (by dsimp only [K]; positivity) (by positivity)
  let cutoff : ℝ := 8 * ((d : ℝ) + 1) / (3 * log 2)
  let N := ⌈cutoff⌉₊
  let Bsmall := (Finset.range (N + 1)).sup (Function.minimalPeriod T)
  refine ⟨max Bsmall Blarge, ?_⟩
  intro n S R a e w hed hn hR0 hRS hperiod hmin hswap hagree
  by_cases hnlarge : cutoff ≤ (n : ℝ)
  · apply le_trans _ (le_max_right Bsmall Blarge)
    have hedR : (e : ℝ) ≤ d := by exact_mod_cast hed
    have hln : 0 < log 2 := log_pos (by norm_num)
    have hminE : 8 * ((e : ℝ) + 1) / (3 * log 2) ≤ n := by
      apply le_trans _ hnlarge
      unfold cutoff
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hmain := near_mechanical_cycle_linear_log hC hRhin hn hR0 hRS hperiod hmin hswap hagree hminE
    have hS : 1 ≤ S := by omega
    have hK : 4 * ((e : ℝ) + 1) ≤ K := by dsimp only [K]; linarith
    have hleft : (S : ℝ) / K ≤ (S : ℝ) / (4 * ((e : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hK
    have hα : 0 ≤ logb 2 3 := logb_nonneg (by norm_num) (by norm_num)
    have hright : (μ + 1) * logb 2 S + ((e : ℝ) + 1) * logb 2 3 + 2 - logb 2 (3 * C)
        ≤ (μ + 1) * logb 2 S + D := by
      dsimp only [D]
      linarith [mul_le_mul_of_nonneg_right hedR hα]
    exact hBlarge S hS ((hleft.trans_lt hmain).trans_le hright)
  · apply le_trans _ (le_max_left Bsmall Blarge)
    have hnN : n ≤ N := by
      have h : (n : ℝ) ≤ N := (le_of_lt (lt_of_not_ge hnlarge)).trans (Nat.le_ceil cutoff)
      exact_mod_cast h
    rw [← hperiod]
    exact Finset.le_sup (f := Function.minimalPeriod T) (Finset.mem_range.mpr (by omega))

/-- `near_mechanical_cycle_length_bounded` 只用 k ≤ K 的 Rhin 下界：结论限于周期 S ≤ K 的循环。 -/
theorem near_mechanical_cycle_length_bounded_upTo {C μ : ℝ} {K : ℕ} (hC : 0 < C) (hμ : 0 ≤ μ)
    (hRhin : RhinBoundUpTo C μ K) (d : ℕ) :
    ∃ B : ℕ, ∀ (n S R a e : ℕ) (w : ℕ → Bool), S ≤ K → e ≤ d → 1 ≤ n → 0 < R → R < S →
      Function.minimalPeriod T n = S → (∀ t < S, n ≤ T^[t] n) →
      CyclicSwapChain S (mechanicalWord S R a) e w → (∀ t < S, w t = trajWord n t) → S ≤ B := by
  let Kd : ℝ := 4 * ((d : ℝ) + 1)
  let D : ℝ := ((d : ℝ) + 1) * logb 2 3 + 2 - logb 2 (3 * C)
  obtain ⟨Blarge, hBlarge⟩ := linear_log_nat_bounded (K := Kd) (A := μ + 1) (B := D)
    (by dsimp only [Kd]; positivity) (by positivity)
  let cutoff : ℝ := 8 * ((d : ℝ) + 1) / (3 * log 2)
  let N := ⌈cutoff⌉₊
  let Bsmall := (Finset.range (N + 1)).sup (Function.minimalPeriod T)
  refine ⟨max Bsmall Blarge, ?_⟩
  intro n S R a e w hSK hed hn hR0 hRS hperiod hmin hswap hagree
  by_cases hnlarge : cutoff ≤ (n : ℝ)
  · apply le_trans _ (le_max_right Bsmall Blarge)
    have hedR : (e : ℝ) ≤ d := by exact_mod_cast hed
    have hln : 0 < log 2 := log_pos (by norm_num)
    have hminE : 8 * ((e : ℝ) + 1) / (3 * log 2) ≤ n := by
      apply le_trans _ hnlarge
      unfold cutoff
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hmain := near_mechanical_cycle_linear_log_upTo hC hRhin hSK hn hR0 hRS hperiod hmin hswap
      hagree hminE
    have hS : 1 ≤ S := by omega
    have hK : 4 * ((e : ℝ) + 1) ≤ Kd := by dsimp only [Kd]; linarith
    have hleft : (S : ℝ) / Kd ≤ (S : ℝ) / (4 * ((e : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hK
    have hα : 0 ≤ logb 2 3 := logb_nonneg (by norm_num) (by norm_num)
    have hright : (μ + 1) * logb 2 S + ((e : ℝ) + 1) * logb 2 3 + 2 - logb 2 (3 * C)
        ≤ (μ + 1) * logb 2 S + D := by
      dsimp only [D]
      linarith [mul_le_mul_of_nonneg_right hedR hα]
    exact hBlarge S hS ((hleft.trans_lt hmain).trans_le hright)
  · apply le_trans _ (le_max_left Bsmall Blarge)
    have hnN : n ≤ N := by
      have h : (n : ℝ) ≤ N := (le_of_lt (lt_of_not_ge hnlarge)).trans (Nat.le_ceil cutoff)
      exact_mod_cast h
    rw [← hperiod]
    exact Finset.le_sup (f := Function.minimalPeriod T) (Finset.mem_range.mpr (by omega))

end Collatz
