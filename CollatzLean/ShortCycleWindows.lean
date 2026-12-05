import CollatzLean.RotationMismatches

/-! # 由短奇偶窗口恢复候选循环的整数状态 -/

namespace Collatz

open Real

/-- 逐位提升，恢复从位置 i 开始的 L 位奇偶窗口对应的模 2^L 代表元。 -/
def cyclicWindowResidue (S : ℕ) (w : ℕ → Bool) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 =>
    let a := cyclicWindowResidue S w i L
    if T^[L] a % 2 = bit (w ((i + L) % S)) then a else a + 2 ^ L

theorem cyclicWindowResidue_lt (S : ℕ) (w : ℕ → Bool) (i L : ℕ) :
    cyclicWindowResidue S w i L < 2 ^ L := by
  induction L with
  | zero => simp [cyclicWindowResidue]
  | succ L ih =>
    rw [pow_succ]
    dsimp only [cyclicWindowResidue]
    split <;> omega

theorem cyclicWindowResidue_parity (S : ℕ) (w : ℕ → Bool) (i L : ℕ) :
    ∀ t < L, T^[t] (cyclicWindowResidue S w i L) % 2 = bit (w ((i + t) % S)) := by
  induction L with
  | zero => omega
  | succ L ih =>
    intro t ht
    dsimp only [cyclicWindowResidue]
    split
    · case isTrue he =>
        by_cases h : t = L
        · simpa only [h] using he
        · exact ih t (by omega)
    · case isFalse he =>
        by_cases h : t = L
        · subst t
          let a := cyclicWindowResidue S w i L
          have ht := T_iter_add a 1 L 0
          simp only [Nat.add_zero, pow_zero, mul_one, one_mul] at ht
          change T^[L] (a + 2 ^ L) % 2 = bit (w ((i + L) % S))
          rw [ht, Nat.add_mod]
          have hodd : 3 ^ oddCount L a % 2 = 1 := by
            rw [Nat.pow_mod]
            norm_num
          rw [hodd]
          have hb := bit_le_one (w ((i + L) % S))
          change T^[L] a % 2 ≠ bit (w ((i + L) % S)) at he
          omega
        · have hprev := terras_parity (cyclicWindowResidue S w i L) 1 L t (by omega)
          simpa only [mul_one, ih t (by omega)] using hprev

/-- 检查每个短窗口恢复出的状态是否为正，并且相邻状态满足整数映射 T。 -/
def checkCyclicWindowOrbit (S L : ℕ) (w : ℕ → Bool) : Bool :=
  (List.range S).all fun i =>
    let a := cyclicWindowResidue S w i L
    let b := cyclicWindowResidue S w ((i + 1) % S) L
    decide (0 < a ∧ T a = b)

/-- 在指定的状态上界内，短窗口检查等价于该串实现一个正整数周期。 -/
theorem checkCyclicWindowOrbit_iff {S L : ℕ} {w : ℕ → Bool} (hS : 0 < S) (hL : 0 < L) :
    checkCyclicWindowOrbit S L w = true ↔
      ∃ n, 1 ≤ n ∧ T^[S] n = n ∧ (∀ i < S, T^[i] n < 2 ^ L) ∧
        (∀ i < S, w i = trajWord n i) := by
  let a := fun i => cyclicWindowResidue S w i L
  constructor
  · intro hcheck
    have hstep (i : ℕ) (hi : i < S) : 0 < a i ∧ T (a i) = a ((i + 1) % S) :=
      of_decide_eq_true (List.all_eq_true.mp hcheck i (List.mem_range.mpr hi))
    have horbit (i : ℕ) : T^[i] (a 0) = a (i % S) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, (hstep _ (Nat.mod_lt _ hS)).2, Nat.mod_add_mod]
    refine ⟨a 0, (hstep 0 hS).1, by simp only [horbit, Nat.mod_self], ?_, ?_⟩
    · intro i hi
      rw [horbit]
      exact cyclicWindowResidue_lt S w _ L
    · intro i hi
      apply bit_inj
      have hp := cyclicWindowResidue_parity S w i L 0 hL
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi, Function.iterate_zero_apply] at hp
      rw [bit_trajWord, horbit, Nat.mod_eq_of_lt hi]
      exact hp.symm
  · rintro ⟨n, hn, hper, hbound, hagree⟩
    have hp : Function.Periodic (fun i => T^[i] n) S := by
      intro i
      change T^[i + S] n = T^[i] n
      rw [Function.iterate_add_apply, hper]
    have ha (i : ℕ) (hi : i < S) : a i = T^[i] n := by
      apply terras_injective (cyclicWindowResidue_lt S w i L) (hbound i hi)
      intro t ht
      have hx := cyclicWindowResidue_parity S w i L t ht
      rw [hagree _ (Nat.mod_lt _ hS), bit_trajWord] at hx
      have he := hp.map_mod_nat (i + t)
      change T^[(i + t) % S] n = T^[i + t] n at he
      rw [he, Nat.add_comm i t, Function.iterate_add_apply] at hx
      exact hx
    apply List.all_eq_true.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    apply decide_eq_true
    change 0 < a i ∧ T (a i) = a ((i + 1) % S)
    rw [ha i hi', ha _ (Nat.mod_lt _ hS)]
    refine ⟨T_iter_pos hn _, ?_⟩
    have he := hp.map_mod_nat (i + 1)
    change T^[(i + 1) % S] n = T^[i + 1] n at he
    rw [he, Function.iterate_succ_apply']

/-- 当最小旋转失配数为正时，通过检查恢复出的周期就是最小周期。 -/
theorem checkCyclicWindowOrbit_minimalPeriod_iff {S L : ℕ} {w : ℕ → Bool}
    (hS : 0 < S) (hL : 0 < L) (hH : 0 < minRotationMismatchCount S w) :
    checkCyclicWindowOrbit S L w = true ↔
      ∃ n, 1 ≤ n ∧ Function.minimalPeriod T n = S ∧ (∀ i < S, T^[i] n < 2 ^ L) ∧
        (∀ i < S, w i = trajWord n i) := by
  constructor
  · intro h
    obtain ⟨n, hn, hper, hbound, hagree⟩ := (checkCyclicWindowOrbit_iff hS hL).mp h
    let q := Function.minimalPeriod T n
    have hp : Function.IsPeriodicPt T S n := hper
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hp.minimalPeriod_dvd hS
    have hqle : q ≤ S := hp.minimalPeriod_le hS
    have hq : q = S := by
      by_contra hne
      have hqS : q < S := Nat.lt_of_le_of_ne hqle hne
      have hqper := (Function.isPeriodicPt_minimalPeriod T n).eq
      change T^[q] n = n at hqper
      have hp' : Function.Periodic (trajWord n) S := by
        intro i
        unfold trajWord
        rw [Function.iterate_add_apply, hper]
      have hz : rotationMismatchCount S w q = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro i hi hdiff
        apply hdiff
        rw [hagree _ (Finset.mem_range.mp hi), hagree _ (Nat.mod_lt _ hS), hp'.map_mod_nat]
        unfold trajWord
        rw [Function.iterate_add_apply, hqper]
      have hh := minRotationMismatchCount_le hq0 hqS w
      omega
    exact ⟨n, hn, hq, hbound, hagree⟩
  · rintro ⟨n, hn, hperiod, hbound, hagree⟩
    have hper := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
    exact (checkCyclicWindowOrbit_iff hS hL).mpr ⟨n, hn, hper, hbound, hagree⟩

/-- 用候选串的全局偏差给每个轨道值统一估高。 -/
theorem cycle_word_iterate_le_of_width {n S i j : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hn : 1 ≤ n) (hper : T^[S] n = n) (hi : i < S) (hj : j < S) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W) :
    (T^[i] n : ℝ) ≤ (T^[j] n : ℝ) * (2 : ℝ) ^ (W + cycleDefect S (wOdd w S)) := by
  let I : Finset ℕ := Finset.range S
  let x := fun t => (T^[t] n : ℝ)
  let hI : I.Nonempty := ⟨i, Finset.mem_range.mpr hi⟩
  have hIS (t : ℕ) (ht : t ∈ I) : t ≤ S := (Finset.mem_range.mp ht).le
  have hprefix (t : ℕ) (ht : t ≤ S) : prefixDrift n t = wordDrift w t := by
    have hc := (w_congr fun u hu => hagree u (hu.trans_le ht)).1
    simp only [prefixDrift, wordDrift, hc, wOdd_trajWord]
  have hdef : -prefixDrift n S = cycleDefect S (wOdd w S) := by
    rw [hprefix _ le_rfl]
    simp [cycleDefect, wordDrift, neg_sub]
  have hwidth' : deviationWidth I hI (prefixDrift n) ≤ W := by
    obtain ⟨u, hu, he₁⟩ := Finset.exists_mem_eq_sup' hI (prefixDrift n)
    obtain ⟨v, hv, he₂⟩ := Finset.exists_mem_eq_inf' hI (prefixDrift n)
    rw [deviationWidth, he₁, he₂, hprefix u (hIS u hu), hprefix v (hIS v hv)]
    exact hwidth u (hIS u hu) v (hIS v hv)
  have hmn : I.inf' hI x ≤ x j := Finset.inf'_le x (Finset.mem_range.mpr hj)
  have hheight := cycle_height_bound hn hper hI hIS
  change I.sup' hI x ≤ I.inf' hI x * (2 : ℝ) ^
    (deviationWidth I hI (prefixDrift n) - prefixDrift n S) at hheight
  calc
    _ ≤ I.sup' hI x := Finset.le_sup' x (Finset.mem_range.mpr hi)
    _ ≤ _ := hheight
    _ ≤ x j * (2 : ℝ) ^ (deviationWidth I hI (prefixDrift n) - prefixDrift n S) :=
      mul_le_mul_of_nonneg_right hmn (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [hwidth', hdef]

private theorem checkCyclicWindowOrbit_of_log_height {n S L j : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hn : 1 ≤ n) (hS : 0 < S) (hL : 0 < L) (hper : T^[S] n = n) (hj : j < S)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W)
    (hsize : logb 2 (T^[j] n) + (W + cycleDefect S (wOdd w S)) < L) :
    checkCyclicWindowOrbit S L w = true := by
  refine (checkCyclicWindowOrbit_iff hS hL).mpr ⟨n, hn, hper, ?_, hagree⟩
  intro i hi
  have hb : (T^[i] n : ℝ) < (2 : ℝ) ^ (L : ℝ) := by
    calc
      _ ≤ (T^[j] n : ℝ) * (2 : ℝ) ^ (W + cycleDefect S (wOdd w S)) :=
        cycle_word_iterate_le_of_width hn hper hi hj hagree hwidth
      _ = (2 : ℝ) ^ (logb 2 (T^[j] n) + (W + cycleDefect S (wOdd w S))) := by
        have hpos : (0 : ℝ) < T^[j] n := by exact_mod_cast T_iter_pos hn j
        conv_rhs =>
          rw [rpow_add (by norm_num), rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ < _ := rpow_lt_rpow_of_exponent_lt (by norm_num) hsize
  rw [rpow_natCast] at hb
  exact_mod_cast hb

/-- 直接使用候选串的对数差选择窗口长度，不需要 Rhin 型下界。 -/
theorem cycle_check_short_windows_of_defect {n S L : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hn : 1 ≤ n) (hS : 0 < S) (hL : 0 < L) (hper : T^[S] n = n)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W)
    (hsize :
      let R := wOdd w S
      let δ := cycleDefect S R
      W + δ + logb 2 (R / (3 * δ * log 2)) < L) :
    checkCyclicWindowOrbit S L w = true := by
  let R := wOdd w S
  let δ := cycleDefect S R
  have hcount : R = oddCount S n := (w_congr hagree).1.trans (wOdd_trajWord n S)
  have hδ : 0 < δ := by
    dsimp only [δ]
    rw [hcount]
    exact cycleDefect_pos hn hS hper
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  let x : ℕ → ℕ := fun i => T^[i] n
  let I := Finset.range S
  have hI : I.Nonempty := ⟨0, Finset.mem_range.mpr hS⟩
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hI x
  have hmin (i : ℕ) (hi : i < S) : T^[j] n ≤ T^[i] n := by
    have hm := Finset.inf'_le x (show i ∈ I from Finset.mem_range.mpr hi)
    rwa [he] at hm
  have hjpos := T_iter_pos hn j
  have hbound := cycle_log_bound hn hper hmin hjpos
  rw [← hcount, ← cycleDefect_mul_log] at hbound
  change δ * log 2 ≤ (R : ℝ) / (3 * (T^[j] n : ℝ)) at hbound
  have hmul := (le_div_iff₀ (by positivity : 0 < 3 * (T^[j] n : ℝ))).mp hbound
  have hratio : (T^[j] n : ℝ) ≤ (R : ℝ) / (3 * δ * log 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hmul]
  have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < T^[j] n by exact_mod_cast hjpos) hratio
  exact checkCyclicWindowOrbit_of_log_height hn hS hL hper (Finset.mem_range.mp hj) hagree hwidth
    (by change W + δ + logb 2 (R / (3 * δ * log 2)) < L at hsize; linarith only [hsize, hlog])

/-- G6.1.3 的整数必要条件。在固定宽度下，Rhin 型上界只要求对数长度的窗口。
所有恢复出的状态都必须通过逐边整数检查。 -/
theorem cycle_check_short_windows_of_width_upTo {K : ℕ} (hRhin : RhinBoundUpTo (1 / 4096) 14 K)
    {n S L : ℕ} {w : ℕ → Bool} {W : ℝ} (hSK : S ≤ K)
    (hn : 1 ≤ n) (hS : 1 < S) (hL : 0 < L)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W)
    (hsize : 2 * W + 15 * logb 2 S + logb 2 (4096 / 3) < L) :
    checkCyclicWindowOrbit S L w = true := by
  have hper : T^[S] n = n := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
  have hδW := cycleDefect_le_wordDrift_width hwidth
  have hrecip : -logb 2 (3 * (1 / 4096)) = logb 2 (4096 / 3) := by
    rw [← logb_inv]
    norm_num
  have hlog : logb 2 n ≤ 15 * logb 2 S + logb 2 (4096 / 3) := by
    simpa only [show (14 : ℝ) + 1 = 15 by norm_num, sub_eq_add_neg, hrecip] using
      cycle_log_min_le_of_rhin_upTo (by norm_num) hRhin hn hS.le hSK hper hmin
  apply checkCyclicWindowOrbit_of_log_height hn (by omega) hL hper (j := 0) (by omega) hagree hwidth
  rw [Function.iterate_zero_apply]
  linarith only [hδW, hlog, hsize]
/-- 完整 Rhin 假设的版本（`cycle_check_short_windows_of_width_upTo` 取 K = S）。 -/
theorem cycle_check_short_windows_of_width (hRhin : RhinBound (1 / 4096) 14)
    {n S L : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hn : 1 ≤ n) (hS : 1 < S) (hL : 0 < L)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W)
    (hsize : 2 * W + 15 * logb 2 S + logb 2 (4096 / 3) < L) :
    checkCyclicWindowOrbit S L w = true :=
  cycle_check_short_windows_of_width_upTo (hRhin.upTo S) le_rfl hn hS hL hperiod hmin hagree hwidth
    hsize


/-- 自然数宽度上界 B 对应的可执行窗口长度。 -/
def shortCycleWindowLength (B S : ℕ) : ℕ :=
  2 * B + 15 * (Nat.log 2 S + 1) + 12

/-- 宽度上界与周期长度已知时，可以只用整数运算选择窗口长度。 -/
theorem cycle_check_short_windows_of_nat_width_upTo {K : ℕ} (hRhin : RhinBoundUpTo (1 / 4096) 14 K)
    {n S B : ℕ} {w : ℕ → Bool} (hSK : S ≤ K)
    (hn : 1 ≤ n) (hS : 1 < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ B) :
    checkCyclicWindowOrbit S (shortCycleWindowLength B S) w = true := by
  apply cycle_check_short_windows_of_width_upTo hRhin hSK hn hS (by unfold shortCycleWindowLength; omega)
    hperiod hmin hagree hwidth
  let q := Nat.log 2 S
  have hlog : logb 2 S < (q : ℝ) + 1 := by
    have hh : (S : ℝ) < (2 : ℝ) ^ (q + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
    have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hh
    rw [logb_pow, logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hC : logb 2 (4096 / 3) ≤ 12 := by
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4096 / 3)
      (show (4096 : ℝ) / 3 ≤ 2 ^ (12 : ℕ) by norm_num)
    rw [logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    exact h
  unfold shortCycleWindowLength
  push_cast
  change 2 * (B : ℝ) + 15 * logb 2 S + logb 2 (4096 / 3) <
    2 * (B : ℝ) + 15 * ((q : ℝ) + 1) + 12
  linarith only [hlog, hC]
/-- 完整 Rhin 假设的版本（`cycle_check_short_windows_of_nat_width_upTo` 取 K = S）。 -/
theorem cycle_check_short_windows_of_nat_width (hRhin : RhinBound (1 / 4096) 14)
    {n S B : ℕ} {w : ℕ → Bool}
    (hn : 1 ≤ n) (hS : 1 < S)
    (hperiod : Function.minimalPeriod T n = S) (hmin : ∀ t < S, n ≤ T^[t] n)
    (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ B) :
    checkCyclicWindowOrbit S (shortCycleWindowLength B S) w = true :=
  cycle_check_short_windows_of_nat_width_upTo (hRhin.upTo S) le_rfl hn hS hperiod hmin hagree hwidth


/-- 一个长度 65 的低偏差、高失配候选，最低位为奇偶串的第 0 位。 -/
def highMismatch65Word (i : ℕ) : Bool := (33379368629343907562 : ℕ).testBit i

private def highMismatch65ScaledPrefix (a b i : ℕ) : ℤ :=
  (a : ℤ) * wOdd highMismatch65Word i - (b : ℤ) * i

set_option maxHeartbeats 600000 in
private theorem highMismatch65Word_scaled_prefix : ∀ i : Fin 66,
    -26 ≤ highMismatch65ScaledPrefix 19 12 i ∧ highMismatch65ScaledPrefix 19 12 i ≤ 10 ∧
      -10 ≤ highMismatch65ScaledPrefix 8 5 i ∧ highMismatch65ScaledPrefix 8 5 i ≤ 5 := by
  decide +kernel

private theorem logb_two_three_ge_nineteen_div_twelve : (19 : ℝ) / 12 ≤ logb 2 3 := by
  have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2 ^ (19 : ℕ))
    (show (2 : ℝ) ^ (19 : ℕ) < 3 ^ (12 : ℕ) by norm_num)
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
  norm_num at h
  linarith

private theorem highMismatch65Word_width (i : ℕ) (hi : i ≤ 65) (j : ℕ) (hj : j ≤ 65) :
    wordDrift highMismatch65Word i - wordDrift highMismatch65Word j ≤ 3 := by
  let a : ℝ := (wOdd highMismatch65Word i : ℝ) - wOdd highMismatch65Word j
  let b : ℝ := (i : ℝ) - j
  have hlo := logb_two_three_ge_nineteen_div_twelve
  have hhi : logb 2 3 ≤ (8 : ℝ) / 5 := by
    have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 3 ^ (5 : ℕ))
      (show (3 : ℝ) ^ (5 : ℕ) < 2 ^ (8 : ℕ) by norm_num)
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    norm_num at h
    linarith
  have hci := highMismatch65Word_scaled_prefix ⟨i, by omega⟩
  have hcj := highMismatch65Word_scaled_prefix ⟨j, by omega⟩
  dsimp only [highMismatch65ScaledPrefix] at hci hcj
  have ha : 19 * a - 12 * b ≤ 36 := by
    dsimp only [a, b]
    have h₁ : 19 * (wOdd highMismatch65Word i : ℝ) - 12 * i ≤ 10 := by exact_mod_cast hci.2.1
    have h₂ : -26 ≤ 19 * (wOdd highMismatch65Word j : ℝ) - 12 * j := by exact_mod_cast hcj.1
    linarith only [h₁, h₂]
  have hb : 8 * a - 5 * b ≤ 15 := by
    dsimp only [a, b]
    have h₁ : 8 * (wOdd highMismatch65Word i : ℝ) - 5 * i ≤ 5 := by
      exact_mod_cast hci.2.2.2
    have h₂ : -10 ≤ 8 * (wOdd highMismatch65Word j : ℝ) - 5 * j := by
      exact_mod_cast hcj.2.2.1
    linarith only [h₁, h₂]
  have he : wordDrift highMismatch65Word i - wordDrift highMismatch65Word j =
      a * logb 2 3 - b := by dsimp only [wordDrift, a, b]; ring
  rw [he]
  by_cases h : 0 ≤ a
  · have hc := mul_le_mul_of_nonneg_left hhi h
    linarith only [hc, hb]
  · have hc := mul_le_mul_of_nonpos_left hlo (le_of_not_ge h)
    linarith only [hc, ha]

private theorem highMismatch65Word_mismatches : minRotationMismatchCount 65 highMismatch65Word = 24 := by
  decide +kernel

private theorem highMismatch65Word_check_fails : checkCyclicWindowOrbit 65 15 highMismatch65Word = false := by
  by_contra h
  have htrue := Bool.eq_true_of_not_eq_false h
  have hstep := of_decide_eq_true (List.all_eq_true.mp htrue 0 (List.mem_range.mpr (by decide)))
  change 0 < cyclicWindowResidue 65 highMismatch65Word 0 15 ∧
    T (cyclicWindowResidue 65 highMismatch65Word 0 15) = cyclicWindowResidue 65 highMismatch65Word 1 15 at hstep
  have h₁ : cyclicWindowResidue 65 highMismatch65Word 0 15 = 9922 := by decide +kernel
  have h₂ : cyclicWindowResidue 65 highMismatch65Word 1 15 = 21345 := by decide +kernel
  have he := hstep.2
  rw [h₁, h₂] at he
  exact (by decide : T 9922 ≠ 21345) he

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 1024 in
/-- 宽度至多 3、最小失配数为 24 的具体候选，由 15 位窗口的整数约束排除。 -/
theorem highMismatch65Word_no_cycle :
    minRotationMismatchCount 65 highMismatch65Word = 24 ∧
      (∀ i ≤ 65, ∀ j ≤ 65, wordDrift highMismatch65Word i - wordDrift highMismatch65Word j ≤ 3) ∧
      ¬ ∃ n, 1 ≤ n ∧ T^[65] n = n ∧ (∀ i < 65, highMismatch65Word i = trajWord n i) := by
  refine ⟨highMismatch65Word_mismatches, highMismatch65Word_width, ?_⟩
  rintro ⟨n, hn, hper, hagree⟩
  have hcount : wOdd highMismatch65Word 65 = 41 := by decide +kernel
  let δ := cycleDefect 65 41
  have hα : logb 2 3 ≤ (485 : ℝ) / 306 := by
    have hp : (3 : ℕ) ^ 306 < 2 ^ 485 := by decide +kernel
    have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 3 ^ (306 : ℕ))
      (show (3 : ℝ) ^ (306 : ℕ) < 2 ^ (485 : ℕ) by exact_mod_cast hp)
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    norm_num at h
    linarith
  have hδsmall : δ ≤ 1 / 12 := by
    dsimp only [δ, cycleDefect]
    norm_num
    linarith only [logb_two_three_ge_nineteen_div_twelve]
  have hδpos : (5 : ℝ) / 306 ≤ δ := by
    dsimp only [δ, cycleDefect]
    norm_num
    linarith only [hα]
  have hln2 : (2 : ℝ) / 3 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have hden : 0 < 3 * δ * log 2 := by
    have : 0 < δ := by linarith only [hδpos]
    positivity
  have hratio : (41 : ℝ) / (3 * δ * log 2) ≤ (2 : ℝ) ^ (11 : ℕ) := by
    apply (div_le_iff₀ hden).mpr
    have hh := mul_le_mul hδpos hln2 (by norm_num) (by linarith only [hδpos])
    norm_num
    nlinarith only [hh]
  have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one] at hlog
  have hsize : 3 + δ + logb 2 (41 / (3 * δ * log 2)) < 15 := by
    norm_num at hlog
    linarith only [hlog, hδsmall]
  have hcheck := cycle_check_short_windows_of_defect (L := 15) hn (by decide) (by decide)
    hper hagree highMismatch65Word_width (by simpa only [hcount, Nat.cast_ofNat, δ] using hsize)
  exact Bool.false_ne_true (highMismatch65Word_check_fails.symm.trans hcheck)

end Collatz
