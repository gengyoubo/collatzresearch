import CollatzLean.CycleHeight
import CollatzLean.CycleMin
import CollatzLean.MechanicalWord
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # G2.1 的局部重复判据及有限待证目标 -/

namespace Collatz

/-- 只在比较的两个位置和循环最小值所在的第 0 位上计算偏差振幅。 -/
noncomputable def localRepeatWidth (h : ℕ → ℝ) (i j : ℕ) : ℝ :=
  deviationWidth ({0, i, j} : Finset ℕ) ⟨0, by simp⟩ h

/-- 从两个循环元素的严格间距下界推出局部得分的上限。 -/
theorem cycle_local_score_lt_threshold {n k i j L P : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (hmin : ∀ t < k, n ≤ T^[t] n) (hi : i < k) (hj : j < k)
    (hspacing : (2 : ℤ) ^ L * 3 ^ P < max (T^[i] n : ℤ) (T^[j] n : ℤ)) :
    let R := (oddCount k n : ℝ)
    let δ := -prefixDrift n k
    (L : ℝ) + P * Real.logb 2 3 - localRepeatWidth (prefixDrift n) i j <
      δ + Real.logb 2 (R / (3 * δ * Real.log 2)) := by
  intro R δ
  let I : Finset ℕ := {0, i, j}
  let x := fun t => (T^[t] n : ℝ)
  have h0I : 0 ∈ I := by simp [I]
  have hiI : i ∈ I := by simp [I]
  have hjI : j ∈ I := by simp [I]
  have hIk (t : ℕ) (ht : t ∈ I) : t < k := by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> omega
  have hinf : I.inf' ⟨i, hiI⟩ x = n := by
    apply le_antisymm
    · simpa only [x, Function.iterate_zero_apply] using (Finset.inf'_le x h0I)
    · apply Finset.le_inf'
      intro t ht
      change (n : ℝ) ≤ (T^[t] n : ℝ)
      exact_mod_cast hmin t (hIk t ht)
  have hsep : (2 : ℝ) ^ L * 3 ^ P < max (x i) (x j) := by
    change (2 : ℝ) ^ L * 3 ^ P < max (T^[i] n : ℝ) (T^[j] n : ℝ)
    exact_mod_cast hspacing
  have hsepM := hsep.trans_le (max_le (Finset.le_sup' x hiI) (Finset.le_sup' x hjI))
  have hheight := cycle_height_bound hn hper (⟨i, hiI⟩ : I.Nonempty) (fun t ht => (hIk t ht).le)
  change I.sup' (⟨i, hiI⟩ : I.Nonempty) x ≤ I.inf' ⟨i, hiI⟩ x *
    (2 : ℝ) ^ (localRepeatWidth (prefixDrift n) i j + δ) at hheight
  rw [hinf] at hheight
  have hlogSep := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (hsepM.trans_le hheight)
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)] at hlogSep
  have hpow : (3 : ℝ) ^ oddCount k n < 2 ^ k := by exact_mod_cast cycle_pow_lt hn hk hper
  have hlogPow := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlogPow
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : δ * Real.log 2 = (k : ℝ) * Real.log 2 - R * Real.log 3 := by
    dsimp only [δ, R, prefixDrift, Real.logb]
    field_simp
    ring
  have hden : 0 < 3 * δ * Real.log 2 := by
    rw [mul_assoc, hδ]
    dsimp only [R]
    linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcycle := cycle_log_bound hn hper hmin hn
  change (k : ℝ) * Real.log 2 - R * Real.log 3 ≤ R / (3 * n) at hcycle
  rw [← hδ] at hcycle
  have hmU : (n : ℝ) ≤ R / (3 * δ * Real.log 2) := by
    apply (le_div_iff₀ hden).2
    calc
      (n : ℝ) * (3 * δ * Real.log 2) = (δ * Real.log 2) * (3 * n) := by ring
      _ ≤ R := (le_div_iff₀ (by positivity)).1 hcycle
  have hlogU := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hnpos hmU
  dsimp only [δ]
  linarith

/-- 正整数循环从最小值 n 出发时，每个双向重复见证的得分都严格低于阈值。 -/
theorem cycle_local_repeat_lt_threshold {n k i j L s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (hmin : ∀ t < k, n ≤ T^[t] n) (hi : i < k) (hj : j < k)
    (hne : T^[i] n ≠ T^[j] n)
    (hfut : ∀ t < L, T^[t] (T^[i] n) % 2 = T^[t] (T^[j] n) % 2)
    (hpast : ∀ t < s,
      T^[t] (T^[i + (k - 1) * s] n) % 2 = T^[t] (T^[j + (k - 1) * s] n) % 2) :
    let R := (oddCount k n : ℝ)
    let δ := -prefixDrift n k
    let P := oddCount s (T^[j + (k - 1) * s] n)
    (L : ℝ) + P * Real.logb 2 3 - localRepeatWidth (prefixDrift n) i j <
      δ + Real.logb 2 (R / (3 * δ * Real.log 2)) :=
  cycle_local_score_lt_threshold hn hk hper hmin hi hj (cycle_spacing hk hper hn hne hfut hpast)

/-- 两个旋转的仿射分子之差。仅对不同的旋转分子使用其赋值作为见证。 -/
def rotationNumeratorGap (w : ℕ → Bool) (k i j : ℕ) : ℤ :=
  (wRem (rotN w k i) k : ℤ) - wRem (rotN w k j) k

/-- 用旋转分子之差的精确 2-adic、3-adic 赋值计算局部得分。 -/
noncomputable def arithmeticRepeatScore (w : ℕ → Bool) (k i j : ℕ) : ℝ :=
  let z := rotationNumeratorGap w k i j
  (padicValInt 2 z : ℝ) + padicValInt 3 z * Real.logb 2 3 -
    localRepeatWidth (fun t => (wOdd w t : ℝ) * Real.logb 2 3 - t) i j

private theorem word_drift_traj (n : ℕ) :
    (fun t => (wOdd (trajWord n) t : ℝ) * Real.logb 2 3 - t) = prefixDrift n := by
  funext t
  simp [prefixDrift, wOdd_trajWord]

private theorem pow_dvd_iff_le_val {p a : ℕ} (hp : p ≠ 1) {z : ℤ} (hz : z ≠ 0) :
    (p : ℤ) ^ a ∣ z ↔ a ≤ padicValInt p z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, padicValInt]
  exact Nat.pow_dvd_iff_le_multiplicity hp (by simpa using hz)

private theorem val_mul_of_isCoprime {p : ℕ} (hp : p ≠ 1) {D z : ℤ} (hD : D ≠ 0) (hz : z ≠ 0)
    (hcop : IsCoprime D (p : ℤ)) : padicValInt p (D * z) = padicValInt p z := by
  have hprod := pow_dvd_iff_le_val (a := padicValInt p z) hp (mul_ne_zero hD hz)
  have hsingle := pow_dvd_iff_le_val (a := padicValInt p (D * z)) hp hz
  apply le_antisymm
  · apply hsingle.mp
    exact hcop.pow_right.symm.dvd_of_dvd_mul_left ((pow_dvd_iff_le_val hp (mul_ne_zero hD hz)).mpr le_rfl)
  · exact hprod.mp (dvd_mul_of_dvd_right ((pow_dvd_iff_le_val hp hz).mpr le_rfl) D)

/-- 第 i 个旋转的分子等于同一分母 D 乘对应循环元素。 -/
theorem cycle_rotation_numerator {n k : ℕ} (hk : 1 ≤ k) (hper : T^[k] n = n) (i : ℕ) :
    (wRem (rotN (trajWord n) k i) k : ℤ) = wD (trajWord n) k * (T^[i] n : ℤ) := by
  have hp : Function.Periodic (trajWord n) k := by
    intro t
    unfold trajWord
    rw [Function.iterate_add_apply, hper]
  have hrot (t : ℕ) (ht : t < k) : rotN (trajWord n) k i t = trajWord (T^[i] n) t := by
    rw [rotN_of_periodic hp i t ht]
    unfold trajWord
    rw [Function.iterate_add_apply]
  obtain ⟨hodd, hrem⟩ := w_congr hrot
  have hround : T^[k] (T^[i] n) = T^[i] n := by
    rw [← Function.iterate_add_apply, Nat.add_comm k i, Function.iterate_add_apply, hper]
  have hD : wD (rotN (trajWord n) k i) k = wD (trajWord n) k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact wD_rotN _ _ _
  calc
    (wRem (rotN (trajWord n) k i) k : ℤ) = (rem k (T^[i] n) : ℤ) := by
      exact_mod_cast (hrem.trans (wRem_trajWord _ _))
    _ = ((2 : ℤ) ^ k - 3 ^ oddCount k (T^[i] n)) * (T^[i] n : ℤ) := (cycle_equation hround).symm
    _ = wD (trajWord n) k * (T^[i] n : ℤ) := by
      rw [← hD, wD, hodd, wOdd_trajWord]

/-- 对不同的整数循环元素，旋转分子之差与点差有相同的 2-adic、3-adic 赋值。 -/
theorem cycle_rotation_gap_val {n k i j : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n)
    (hne : T^[i] n ≠ T^[j] n) {p : ℕ} (hp : p = 2 ∨ p = 3) :
    padicValInt p (rotationNumeratorGap (trajWord n) k i j) =
      padicValInt p ((T^[i] n : ℤ) - T^[j] n) := by
  have hz : (T^[i] n : ℤ) - T^[j] n ≠ 0 := by omega
  have h2 : IsCoprime (wD (trajWord n) k) 2 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact D_coprime_two _ _
  have hD : wD (trajWord n) k ≠ 0 := by
    unfold wD
    rw [wOdd_trajWord]
    have hlt : (3 : ℤ) ^ oddCount k n < 2 ^ k := by exact_mod_cast cycle_pow_lt hn hk hper
    exact sub_ne_zero.mpr hlt.ne'
  have hcop : IsCoprime (wD (trajWord n) k) (p : ℤ) := by
    rcases hp with rfl | rfl
    · exact h2
    · have hjpos : 0 < oddCount k n := by
        have hklen := cycle_len_le (m := 1) hn hper (fun t _ => T_iter_pos hn t) le_rfl
        omega
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      unfold wD
      rw [wOdd_trajWord, hl]
      exact D_coprime_three _ _
  rw [rotationNumeratorGap, cycle_rotation_numerator hk hper, cycle_rotation_numerator hk hper, ← mul_sub]
  exact val_mul_of_isCoprime (by rcases hp with rfl | rfl <;> decide) hD hz hcop

/-- 算术局部得分对正整数循环仍满足同一个严格上界。 -/
theorem cycle_arithmetic_repeat_lt_threshold {n k i j : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (hmin : ∀ t < k, n ≤ T^[t] n) (hi : i < k) (hj : j < k)
    (hne : T^[i] n ≠ T^[j] n) :
    let R := (oddCount k n : ℝ)
    let δ := -prefixDrift n k
    arithmeticRepeatScore (trajWord n) k i j < δ + Real.logb 2 (R / (3 * δ * Real.log 2)) := by
  let z := (T^[i] n : ℤ) - T^[j] n
  have hz : z ≠ 0 := by dsimp only [z]; omega
  let L := padicValInt 2 z
  let P := padicValInt 3 z
  have h2 : (2 : ℤ) ^ L ∣ z := (pow_dvd_iff_le_val (by decide) hz).mpr le_rfl
  have h3 : (3 : ℤ) ^ P ∣ z := (pow_dvd_iff_le_val (by decide) hz).mpr le_rfl
  have hb := spacing_bound hne h2 h3
  have hx : (1 : ℤ) ≤ T^[i] n := by exact_mod_cast T_iter_pos hn i
  have hy : (1 : ℤ) ≤ T^[j] n := by exact_mod_cast T_iter_pos hn j
  have hmax : |z| < max (T^[i] n : ℤ) (T^[j] n : ℤ) := by
    rw [abs_lt]
    dsimp only [z]
    constructor <;>
      linarith [le_max_left (T^[i] n : ℤ) (T^[j] n), le_max_right (T^[i] n : ℤ) (T^[j] n)]
  have hbound := cycle_local_score_lt_threshold hn hk hper hmin hi hj (hb.trans_lt hmax)
  simpa only [arithmeticRepeatScore, cycle_rotation_gap_val hn hk hper hne (Or.inl rfl),
    cycle_rotation_gap_val hn hk hper hne (Or.inr rfl), word_drift_traj, L, P, z] using hbound

/-- 对同一对不同的整数循环元素，窗口所得的局部得分不超过算术得分。 -/
theorem cycle_local_repeat_le_arithmetic {n k i j L s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (hne : T^[i] n ≠ T^[j] n)
    (hfut : ∀ t < L, T^[t] (T^[i] n) % 2 = T^[t] (T^[j] n) % 2)
    (hpast : ∀ t < s,
      T^[t] (T^[i + (k - 1) * s] n) % 2 = T^[t] (T^[j + (k - 1) * s] n) % 2) :
    let P := oddCount s (T^[j + (k - 1) * s] n)
    (L : ℝ) + P * Real.logb 2 3 - localRepeatWidth (prefixDrift n) i j ≤
      arithmeticRepeatScore (trajWord n) k i j := by
  intro P
  let z := (T^[i] n : ℤ) - T^[j] n
  have hz : z ≠ 0 := by dsimp only [z]; omega
  have h2 := two_pow_dvd_of_same hfut
  have h3 := spacing_three hpast
  rw [cycle_back hk hper i s, cycle_back hk hper j s] at h3
  have hL : (L : ℝ) ≤ padicValInt 2 z := by
    exact_mod_cast ((pow_dvd_iff_le_val (p := 2) (by decide) hz).mp h2)
  have hP : (P : ℝ) ≤ padicValInt 3 z := by
    exact_mod_cast ((pow_dvd_iff_le_val (p := 3) (by decide) hz).mp h3)
  have hlog : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  simp only [arithmeticRepeatScore, cycle_rotation_gap_val hn hk hper hne (Or.inl rfl),
    cycle_rotation_gap_val hn hk hper hne (Or.inr rfl), word_drift_traj]
  exact sub_le_sub_right (add_le_add hL (mul_le_mul_of_nonneg_right hP hlog)) _

/-- 两个位置开始的循环窗口逐位相同。 -/
def SharedCyclicWindow (w : ℕ → Bool) (k i j len : ℕ) : Prop :=
  ∀ t < len, w ((i + t) % k) = w ((j + t) % k)

/-- G2.1a（有限命题）：在 S = 65、R = 41 的斜率上，机械词做一次循环相邻交换后，
以最小旋转分子为起点，存在共享未来 ≥ 12 步、共享过去 ≥ 1 个奇数步的两处位置，
且三点的偏差振幅 ≤ 3。 -/
def G21SingleSwap65 : Prop :=
  ∀ w : ℕ → Bool,
    (∃ a p : ℕ, p < 65 ∧
      mechanicalWord 65 41 a p ≠ mechanicalWord 65 41 a ((p + 1) % 65) ∧
      ∀ t < 65, w t = mechanicalWord 65 41 a (Equiv.swap p ((p + 1) % 65) t)) →
    (∀ t < 65, wRem w 65 ≤ wRem (rotN w 65 t) 65) →
    ∃ i j L s : ℕ, i < j ∧ j < 65 ∧ 12 ≤ L ∧ L ≤ 65 ∧ s ≤ 65 ∧
      SharedCyclicWindow w 65 i j L ∧ SharedCyclicWindow w 65 (i + 65 - s) (j + 65 - s) s ∧
      1 ≤ wOdd (fun t => w ((j + 65 - s + t) % 65)) s ∧
      localRepeatWidth (fun t => (wOdd w t : ℝ) * Real.logb 2 3 - t) i j ≤ 3

end Collatz
