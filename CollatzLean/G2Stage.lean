import CollatzLean.G2StageCert
import CollatzLean.G2Constant
import CollatzLean.G8

/-! # 第二、三阶段的有限验证
只对非平凡周期点要求下界。Bařina 的收敛验证是这个前提的充分条件。
-/
namespace Collatz.Stage
open Finset Real

def FloorOK (B : ℕ) : Prop :=
  ∀ x k : ℕ, 3 ≤ x → 1 ≤ k → T^[k] x = x → B ≤ x

theorem floor_of_verified {B : ℕ} (hv : BarinaVerified B) : FloorOK B := by
  intro x k hx hk hp
  exact cycle_mem_ge_of_barina hv (by omega : 1 ≤ x) hk hp (by omega) (by omega) 0

/-- 壳层只占原累计包络的一半，因 2(41999 + 25³) < 49³。 -/
theorem shell_half {B : ℕ} (hb : 1 ≤ B)
    (hs : ∀ {t : ℕ}, 3 ≤ t → 2 * (3*B+1)^tailJ t ≤ B^tailJ t * 2^(t-2))
    (he : ∀ u : ℕ, (cycBelow B (2^u)).card * 25^u ≤ 49^u)
    {t : ℕ} (ht : 300 ≤ t) :
    2 * ((cycShell B t).card : ℝ) ≤ (49/25 : ℝ)^(t+1) := by
  obtain ⟨w,rfl⟩ : ∃ w, t = w+2 := ⟨t-2, by omega⟩
  have h := cycShell_card_le (t := w+2) hb (hs (t := w+2) (by omega))
  have hbt := tail_binTail ht
  rw [Nat.add_sub_cancel] at h hbt
  have hu : 2 * (cycShell B (w+2)).card * 25^(w+2+1) ≤ 49^(w+2+1) := by
    calc
      _ ≤ 2 * (binTail (w+2) (tailJ (w+2)) + (cycBelow B (2^w)).card) * 25^(w+2+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = 2 * (binTail (w+2) (tailJ (w+2)) * 25^(w+2+1)) +
          31250 * ((cycBelow B (2^w)).card * 25^w) := by ring
      _ ≤ 2 * (41999 * 49^w) + 31250 * 49^w :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hbt) (Nat.mul_le_mul_left _ (he w))
      _ ≤ 49^(w+2+1) := by rw [show w+2+1 = w+3 by omega, pow_add]; omega
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast hu

def ShellBound (B : ℕ) (W : ℝ) : Prop :=
  ∀ P : Finset ℕ, (∀ x ∈ P, OnCycleAbove B x) → ∑ x ∈ P, (1 : ℝ)/(3*x) ≤ W

theorem bound_of_shells {B : ℕ} {W : ℝ}
    (hf : ∑ t ∈ range 300, ((cycShell B t).card : ℝ)/(3*2^t) ≤ W)
    (ht : ∀ {t : ℕ}, 300 ≤ t → 2 * ((cycShell B t).card : ℝ) ≤ (49/25 : ℝ)^(t+1)) :
    ShellBound B (W + 1/20) := by
  intro P hP
  obtain ⟨n, hn⟩ := exists_nat_subset_range P
  have hx : ∀ x ∈ P, x < 2 ^ max n 300 := by
    intro x h
    exact lt_trans ((mem_range.mp (hn h)).trans_le (le_max_left n 300)) Nat.lt_two_pow_self
  have hu := sum_inv_le_shells P hP _ hx
  rw [← sum_range_add_sum_Ico _ (le_max_right n 300)] at hu
  refine hu.trans (add_le_add hf ?_)
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [mul_sum, show (2 : ℝ)*(1/20) = 1/10 by norm_num]
  refine le_trans (sum_le_sum (fun t h => ?_)) (tail_weight_le 300 _ tail_numeric)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ht (mem_Ico.mp h).1) (by positivity)

theorem bound55 : ShellBound (2^55) (3/4+1/20) := by
  apply bound_of_shells (B := Stage55.B55) _ (shell_half Stage55.one_le_B55
    Stage55.tail_hs Stage55.cycBelow_envelope)
  refine le_trans (sum_le_sum (fun t h => ?_))
    (Stage55.weight_le_of_nat 300 Stage55.certCnt Stage55.cert_weight)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Stage55.cycShell_le_certCnt (mem_range.mp h)

theorem bound71 : ShellBound (2^71) (2/5+1/20) := by
  apply bound_of_shells (B := B71) _ (shell_half one_le_B71 tail_hs cycBelow_envelope)
  refine le_trans (sum_le_sum (fun t h => ?_)) (weight_le_of_nat 300 certCnt cert_weight)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast cycShell_le_certCnt (mem_range.mp h)

/-- 单步不等式。整圈求和时，最后两项的差望远镜消去。 -/
theorem recip_step {x : ℕ} (hx : 1 ≤ x) :
    4 * (((x%2 : ℕ) : ℝ)/(3*x)) ≤
    3 * ((1 : ℝ)/(3*x)) - 3 * (1/(3*(T x : ℝ)) - 1/(3*x)) := by
  have hp : (0 : ℝ) < x := by exact_mod_cast hx
  have hq : (0 : ℝ) < T x := by exact_mod_cast T_pos hx
  have he := two_mul_T x
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [h, pow_zero, one_mul, add_zero] at he
    have e : 2 * (T x : ℝ) = x := by exact_mod_cast he
    rw [h, Nat.cast_zero]
    field_simp
    linarith
  · rw [h, pow_one] at he
    have e : 2 * (T x : ℝ) = 3*x+1 := by exact_mod_cast he
    rw [h, Nat.cast_one]
    field_simp
    linarith

theorem gap_bound {B n S : ℕ} {W : ℝ} (hb : FloorOK B) (hw : ShellBound B W)
    (hn : 3 ≤ n) (hs : 1 ≤ S) (hm : Function.minimalPeriod T n = S) :
    (S : ℝ)*log 2 - oddCount S n*log 3 ≤ 3/4*W := by
  have hp : T^[S] n = n := hm ▸ Function.iterate_minimalPeriod
  have hn' : 1 ≤ n := by omega
  have hall (i : ℕ) : 3 ≤ T^[i] n := by
    by_contra! h
    have hh := T_iter_pos hn' i
    have hh' := T_iter_mem_one_two (x := T^[i] n) (by omega) (S*i-i)
    rw [iterate_back hs hp] at hh'
    omega
  have hc (i : ℕ) : OnCycleAbove B (T^[i] n) := by
    refine ⟨T_iter_pos hn' i, ⟨S,hs,T_iter_periodic hp i⟩, fun t => ?_⟩
    rw [← Function.iterate_add_apply]
    exact hb _ S (hall _) hs (T_iter_periodic hp _)
  have hi : Set.InjOn (fun i => T^[i] n) ↑(range S) := by
    intro i h j h' e
    rw [← hm] at h h'
    exact Function.iterate_injOn_Iio_minimalPeriod (mem_range.mp h) (mem_range.mp h') e
  have hu := hw ((range S).image (fun i => T^[i] n)) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hc i)
  rw [sum_image hi] at hu
  let f := fun i : ℕ => (1 : ℝ)/(3*(T^[i] n : ℝ))
  have ht : ∑ i ∈ range S, (f (i+1)-f i) = 0 := by
    rw [sum_range_sub, show f S = f 0 by simp [f,hp], sub_self]
  have hsum : ∑ i ∈ range S, 4 * (((T^[i] n%2 : ℕ) : ℝ)/(3*(T^[i] n : ℝ))) ≤
      ∑ i ∈ range S, (3*f i - 3*(f (i+1)-f i)) := by
    apply sum_le_sum
    intro i _
    unfold f
    rw [Function.iterate_succ_apply']
    exact recip_step (T_iter_pos hn' i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, ht] at hsum
  change ∑ i ∈ range S, f i ≤ W at hu
  linarith [cycle_gap_le_sum_inv hn' hp]

/-- 只须为有限范围内 3 mod 4 的起点各给出一次严格下降。 -/
def Descent (B : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x < B → x % 4 = 3 → ∃ t, T^[t] x < x

theorem floor_of_descent {B : ℕ} (hd : Descent B) : FloorOK B := by
  intro x k hx hk hp
  by_contra! h
  let p := fun n : ℕ => ∃ t : ℕ, T^[t] x = n
  have hex : ∃ n, p n := ⟨x,0,rfl⟩
  classical
  let m := Nat.find hex
  obtain ⟨i,hi⟩ := Nat.find_spec hex
  change T^[i] x = m at hi
  have hmin (t : ℕ) : m ≤ T^[t] m := by
    apply Nat.find_min' hex
    exact ⟨t+i, by rw [Function.iterate_add_apply, hi]⟩
  have hm : 3 ≤ m := by
    have hpos := T_iter_pos (by omega : 1 ≤ x) i
    by_contra! hl
    have hh := T_iter_mem_one_two (x := T^[i] x) (by omega) (k*i-i)
    rw [iterate_back hk hp] at hh
    omega
  have hmx : m ≤ x := Nat.find_min' hex ⟨0,rfl⟩
  have hr : m % 4 = 3 := by
    have h1 : m ≤ T m := hmin 1
    have h2 : m ≤ T (T m) := hmin 2
    unfold T at h1 h2
    split_ifs at h1 h2 <;> omega
  obtain ⟨t,ht⟩ := hd m hm (by omega) hr
  exact not_lt.mpr (hmin t) ht

/-- 阶段目标使用自然数 D 和 gcd，δ = S - R log₂ 3。 -/
def Target (a : ℝ) : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S → 1 ≤ wOdd w S →
    3^wOdd w S < 2^S → a ≤ cycleDefect S (wOdd w S) →
    5 * Nat.gcd (wRem w S) (2^S - 3^wOdd w S) ≤ 2^S - 3^wOdd w S

theorem target_of_bound {a W : ℝ} {B : ℕ} (hb : FloorOK B) (hc : ShellBound B W)
    (hl : 3/4*W < a*log 2) (ht : 2*log 2 - log 3 < a*log 2) : Target a := by
  intro w S hs hw hr hD ha
  apply (five_gcd_iff_not_dvd (Nat.sub_pos_of_lt hD) (powGap_coprime_six hs hr hD)).mpr
  intro hd
  let n := G8.quotient w S
  obtain ⟨hp, hbits⟩ := boehm_sontacchi hD hd
  change T^[S] n = n at hp
  have he : ∀ t < S, w t = trajWord n t := by
    intro t h
    apply bit_inj
    rw [bit_trajWord]
    exact (hbits t h).symm
  have hm : Function.minimalPeriod T n = S := by
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hs hp) (le_of_not_gt ?_)
    intro h
    exact (G8.primitive_iff hs hp he).mp hw _ (one_le_minimalPeriod hs hp) h
      Function.iterate_minimalPeriod
  have hlow := mul_le_mul_of_nonneg_right ha (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [cycleDefect_mul_log] at hlow
  by_cases hn : 3 ≤ n
  · rw [(w_congr he).1, wOdd_trajWord] at hlow
    exact (not_lt.mpr hlow) ((gap_bound hb hc hn hs hm).trans_lt hl)
  · have hp2 : T^[2] n = n := by interval_cases n <;> decide
    have hu : S ≤ 2 := hm ▸ Function.IsPeriodicPt.minimalPeriod_le (by decide : 0 < 2) hp2
    have h1 : (S : ℝ) ≤ 2 := by exact_mod_cast hu
    have h2 : (1 : ℝ) ≤ wOdd w S := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_right h1 (log_pos (by norm_num : (1 : ℝ) < 2)).le,
      mul_le_mul_of_nonneg_right h2 (log_pos (by norm_num : (1 : ℝ) < 3)).le]

theorem stage2 (hb : FloorOK (2^55)) : Target (7/8) :=
  target_of_bound hb bound55 (by linarith [log_two_gt_d9])
    (by linarith [log_two_lt_d9, log_three_gt_d9])

theorem stage2_descent (hd : Descent (2^55)) : Target (7/8) :=
  stage2 (floor_of_descent hd)

theorem stage2_verified (hv : BarinaVerified (2^55)) : Target (7/8) :=
  stage2 (floor_of_verified hv)

theorem stage3 (hb : FloorOK (2^71)) : Target (1/2) :=
  target_of_bound hb bound71 (by linarith [log_two_gt_d9])
    (by linarith [log_two_lt_d9, log_three_gt_d9])

theorem stage3_verified (hv : BarinaVerified (2^71)) : Target (1/2) :=
  stage3 (floor_of_verified hv)

end Collatz.Stage
