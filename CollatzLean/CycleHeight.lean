import CollatzLean.Spacing

/-!
# 命题 9.1：循环高度与前缀偏差

在同一组指标上取轨道的最小值 m、最大值 M 和前缀偏差的振幅 W。
可以取合并映射 T 的全部步，也可以只取奇数项的指标。
-/

namespace Collatz

/-- 给定指标集上的前缀偏差振幅。 -/
noncomputable def deviationWidth (I : Finset ℕ) (hI : I.Nonempty) (h : ℕ → ℝ) : ℝ :=
  I.sup' hI h - I.inf' hI h

/-- 前 i 步的线性对数变化 Rᵢ·log₂ 3 − i。整圈的值为 −δ。 -/
noncomputable def prefixDrift (n i : ℕ) : ℝ :=
  oddCount i n * Real.logb 2 3 - i

private theorem inf_pos_of_pos {I : Finset ℕ} {hI : I.Nonempty} {x : ℕ → ℝ}
    (hx : ∀ i ∈ I, 0 < x i) : 0 < I.inf' hI x := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hI x
  rw [heq]
  exact hx i hi

/-- 正实值循环的高度定理。每一步的实际对数增量至少等于线性部分，
因此前缀的修正项单调，且介于 0 与整圈修正 −h k 之间。 -/
theorem height_discrepancy_of_steps (x h : ℕ → ℝ) {k : ℕ} {I : Finset ℕ}
    (hI : I.Nonempty) (hIk : ∀ i ∈ I, i ≤ k) (hx : ∀ i ≤ k, 0 < x i)
    (hper : x k = x 0) (h0 : h 0 = 0)
    (hstep : ∀ i < k, h (i + 1) - h i ≤ Real.logb 2 (x (i + 1)) - Real.logb 2 (x i)) :
    |Real.logb 2 (I.sup' hI x / I.inf' hI x) - deviationWidth I hI h| ≤ -h k := by
  let e (i : ℕ) := Real.logb 2 (x i) - Real.logb 2 (x 0) - h i
  have hmono {i j : ℕ} (hij : i ≤ j) (hjk : j ≤ k) : e i ≤ e j := by
    induction j with
    | zero =>
      have hi : i = 0 := by omega
      simp [hi]
    | succ j ih =>
      by_cases heq : i = j + 1
      · simp [heq]
      · refine (ih (by omega) (by omega)).trans ?_
        dsimp only [e]
        linarith [hstep j (by omega)]
  have hstart : e 0 = 0 := by simp [e, h0]
  have hend : e k = -h k := by simp [e, hper]
  have herror (i : ℕ) (hi : i ∈ I) : 0 ≤ e i ∧ e i ≤ -h k := by
    constructor
    · simpa only [hstart] using hmono (Nat.zero_le i) (hIk i hi)
    · simpa only [hend] using hmono (hIk i hi) (le_refl k)
  obtain ⟨iM, hiM, hM⟩ := Finset.exists_mem_eq_sup' hI x
  obtain ⟨im, him, hm⟩ := Finset.exists_mem_eq_inf' hI x
  have hMpos : 0 < I.sup' hI x := hM ▸ hx iM (hIk iM hiM)
  have hmpos : 0 < I.inf' hI x := hm ▸ hx im (hIk im him)
  rw [Real.logb_div hMpos.ne' hmpos.ne', deviationWidth]
  apply abs_le.mpr
  constructor
  · obtain ⟨iH, hiH, hH⟩ := Finset.exists_mem_eq_sup' hI h
    obtain ⟨ih, hih, hh⟩ := Finset.exists_mem_eq_inf' hI h
    have hlogH := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (hx iH (hIk iH hiH)) (Finset.le_sup' x hiH)
    have hlogh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hmpos (Finset.inf'_le x hih)
    have heH := (herror iH hiH).1
    have heh := (herror ih hih).2
    dsimp only [e] at heH heh
    rw [hH, hh]
    linarith
  · have hH := Finset.le_sup' h hiM
    have hh := Finset.inf'_le h him
    have heM := (herror iM hiM).2
    have hem := (herror im him).1
    dsimp only [e] at heM hem
    rw [hM, hm]
    linarith

private theorem prefixDrift_step {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    prefixDrift n (i + 1) - prefixDrift n i ≤
      Real.logb 2 (T^[i + 1] n : ℝ) - Real.logb 2 (T^[i] n : ℝ) := by
  have hnat : 3 ^ (T^[i] n % 2) * T^[i] n ≤ 2 * T^[i + 1] n := by
    rw [Function.iterate_succ_apply', two_mul_T]
    exact Nat.le_add_right _ _
  have hreal : (3 : ℝ) ^ (T^[i] n % 2) * (T^[i] n : ℝ) ≤ 2 * (T^[i + 1] n : ℝ) := by
    exact_mod_cast hnat
  have hxi : 0 < (T^[i] n : ℝ) := by exact_mod_cast (T_iter_pos hn i)
  have hxs : 0 < (T^[i + 1] n : ℝ) := by exact_mod_cast (T_iter_pos hn (i + 1))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rw [Real.logb_mul (by positivity) hxi.ne', Real.logb_mul (by norm_num) hxs.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  unfold prefixDrift
  rw [oddCount, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

/-- 命题 9.1 的整数循环形式。取同一组指标上的 m、M、W，则
|log₂(M/m) − W| ≤ δ，其中 δ = k − R·log₂ 3。 -/
theorem cycle_height_discrepancy {n k : ℕ} (hn : 1 ≤ n) (hper : T^[k] n = n)
    {I : Finset ℕ} (hI : I.Nonempty) (hIk : ∀ i ∈ I, i ≤ k) :
    let x := fun i => (T^[i] n : ℝ)
    |Real.logb 2 (I.sup' hI x / I.inf' hI x) - deviationWidth I hI (prefixDrift n)| ≤
      -prefixDrift n k := by
  apply height_discrepancy_of_steps _ _ hI hIk
  · intro i _
    exact_mod_cast (T_iter_pos hn i)
  · simpa using congrArg (fun t : ℕ => (t : ℝ)) hper
  · simp [prefixDrift, oddCount]
  · intro i _
    exact prefixDrift_step hn i

/-- 命题 9.1 给出的高度上界 M ≤ m·2^(W+δ)。 -/
theorem cycle_height_bound {n k : ℕ} (hn : 1 ≤ n) (hper : T^[k] n = n)
    {I : Finset ℕ} (hI : I.Nonempty) (hIk : ∀ i ∈ I, i ≤ k) :
    let x := fun i => (T^[i] n : ℝ)
    I.sup' hI x ≤ I.inf' hI x * (2 : ℝ) ^ (deviationWidth I hI (prefixDrift n) - prefixDrift n k) := by
  intro x
  have hpos (i : ℕ) (_ : i ∈ I) : 0 < x i := by
    change 0 < (T^[i] n : ℝ)
    exact_mod_cast (T_iter_pos hn i)
  have hm : 0 < I.inf' hI x := inf_pos_of_pos hpos
  have hM : 0 < I.sup' hI x := by
    obtain ⟨i, hi⟩ := hI
    exact (hpos i hi).trans_le (Finset.le_sup' x hi)
  have hheight := (abs_le.mp (cycle_height_discrepancy hn hper hI hIk)).2
  have hlog : Real.logb 2 (I.sup' hI x / I.inf' hI x) ≤
      deviationWidth I hI (prefixDrift n) - prefixDrift n k := by linarith
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
  rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hM hm)] at hp
  simpa only [mul_comm] using (div_le_iff₀ hm).mp hp

/-- 结合命题 9.1 与间距定理，得到 m > 2^(L + P·log₂ 3 − W − δ)。
间距中比较的两个指标属于取极值的同一指标集。 -/
theorem cycle_spacing_min_bound {n k i j L s : ℕ} (hk : 1 ≤ k) (hper : T^[k] n = n) (hn : 1 ≤ n)
    {I : Finset ℕ} (hi : i ∈ I) (hj : j ∈ I) (hIk : ∀ t ∈ I, t ≤ k)
    (hne : T^[i] n ≠ T^[j] n)
    (hfut : ∀ t < L, T^[t] (T^[i] n) % 2 = T^[t] (T^[j] n) % 2)
    (hpast : ∀ t < s,
      T^[t] (T^[i + (k - 1) * s] n) % 2 = T^[t] (T^[j + (k - 1) * s] n) % 2) :
    let hI : I.Nonempty := ⟨i, hi⟩
    let P := oddCount s (T^[j + (k - 1) * s] n)
    (2 : ℝ) ^ (L + (P : ℝ) * Real.logb 2 3 - deviationWidth I hI (prefixDrift n) + prefixDrift n k) <
      I.inf' hI (fun t => (T^[t] n : ℝ)) := by
  intro hI P
  let x := fun t => (T^[t] n : ℝ)
  let W := deviationWidth I hI (prefixDrift n)
  let m := I.inf' hI x
  let M := I.sup' hI x
  have hpos (t : ℕ) (_ : t ∈ I) : 0 < x t := by
    change 0 < (T^[t] n : ℝ)
    exact_mod_cast (T_iter_pos hn t)
  have hm : 0 < m := inf_pos_of_pos hpos
  have hM : 0 < M := (hpos i hi).trans_le (Finset.le_sup' x hi)
  have hsep : (2 : ℝ) ^ L * 3 ^ P < max (x i) (x j) := by
    change (2 : ℝ) ^ L * 3 ^ oddCount s (T^[j + (k - 1) * s] n) <
      max (T^[i] n : ℝ) (T^[j] n : ℝ)
    exact_mod_cast (cycle_spacing hk hper hn hne hfut hpast)
  have hsepM := hsep.trans_le (max_le (Finset.le_sup' x hi) (Finset.le_sup' x hj))
  have hsepLog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hsepM
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hsepLog
  have hheight : Real.logb 2 (M / m) - W ≤ -prefixDrift n k :=
    (abs_le.mp (cycle_height_discrepancy hn hper hI hIk)).2
  rw [Real.logb_div hM.ne' hm.ne'] at hheight
  have hlt : (L : ℝ) + P * Real.logb 2 3 - W + prefixDrift n k < Real.logb 2 m := by
    change (L : ℝ) + P * Real.logb 2 3 < Real.logb 2 M at hsepLog
    linarith
  apply (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt).trans_eq
  exact Real.rpow_logb (by norm_num) (by norm_num) hm

end Collatz
