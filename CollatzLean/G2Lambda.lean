import CollatzLean.CycleTail
import CollatzLean.G8

/-! # G2 的整数循环分支
把最小周期上的证书转为本原串结论。大周期的加权倒数和界是显式前提。
-/
namespace Collatz.G2Lambda

open Real Finset

/-- Rδ 的阈值与自然对数形式等价。 -/
theorem threshold_iff (S R : ℕ) (C : ℝ) :
    (R : ℝ) * cycleDefect S R < C ↔
    (R : ℝ) * (S * log 2 - R * log 3) < C * log 2 := by
  rw [← cycleDefect_mul_log, ← mul_assoc, mul_lt_mul_iff_left₀ (log_pos (by norm_num : (1 : ℝ) < 2))]

/-- 只在一个最小周期内取不同的奇数点。 -/
noncomputable def oddRecip (n : ℕ) : ℝ :=
  ∑ x ∈ cycleOddPts n (Function.minimalPeriod T n), (1 : ℝ) / x

theorem gap_le_recip {n S : ℕ} (hn : 1 ≤ n) (hm : Function.minimalPeriod T n = S) :
    3 * ((S : ℝ) * log 2 - oddCount S n * log 3) ≤ oddRecip n := by
  subst S
  refine (mul_le_mul_of_nonneg_left (cycle_gap_le_sum_cycleOddPts hn)
    (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
  unfold oddRecip
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem defect_of_recip {n S : ℕ} (hn : 1 ≤ n) (hm : Function.minimalPeriod T n = S)
    (h : (oddCount S n : ℝ) * oddRecip n < 9 * log 2) :
    (oddCount S n : ℝ) * cycleDefect S (oddCount S n) < 3 := by
  apply (threshold_iff _ _ _).mpr
  linarith [mul_le_mul_of_nonneg_left (gap_le_recip hn hm) (Nat.cast_nonneg (α := ℝ) (oddCount S n))]

/-- 仅需高度下界 B。此处不依赖任何计算验证。 -/
theorem defect_of_height {n S B : ℕ} (hn : 1 ≤ n) (hp : T^[S] n = n)
    (hB : 1 ≤ B) (hmin : ∀ i < S, B ≤ T^[i] n)
    (hR : (oddCount S n : ℝ)^2 < 9 * B * log 2) :
    (oddCount S n : ℝ) * cycleDefect S (oddCount S n) < 3 := by
  apply (threshold_iff _ _ _).mpr
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cycle_log_bound hn hp hmin hB)
    (Nat.cast_nonneg _)) ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

/-- 2^71 的外部验证足以覆盖 R ≤ 1200 亿。 -/
theorem defect_of_barina_small {n S : ℕ} (hv : BarinaVerified (2^71))
    (hn : 1 ≤ n) (h1 : n ≠ 1) (h2 : n ≠ 2) (hs : 1 ≤ S) (hp : T^[S] n = n)
    (hr : oddCount S n ≤ 120000000000) :
    (oddCount S n : ℝ) * cycleDefect S (oddCount S n) < 3 := by
  refine defect_of_height hn hp (B := 2^71) (by norm_num)
    (fun i _ => cycle_mem_ge_of_barina hv hn hs hp h1 h2 i) ?_
  have h : (oddCount S n : ℝ) ≤ 120000000000 := by exact_mod_cast hr
  have hl := Real.log_two_gt_d9
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (oddCount S n)]

/-- 原始串上的整数分支。非平凡性用 c/D ≥ 3 表示。 -/
theorem primitive_gap {w : ℕ → Bool} {S : ℕ} (hv : BarinaVerified (2^71))
    (hs : 1 ≤ S) (hw : WordPrimitive w S) (hd : 3^wOdd w S < 2^S)
    (hc : (2^S - 3^wOdd w S) ∣ wRem w S) (hn : 3 ≤ G8.quotient w S) :
    (S : ℝ) * log 2 - wOdd w S * log 3 ≤ 1/2 ∧
    (S : ℤ) = ⌈(wOdd w S : ℝ) * logb 2 3⌉ := by
  let n := G8.quotient w S
  have hn' : 3 ≤ n := hn
  obtain ⟨hp, hb⟩ := boehm_sontacchi hd hc
  change T^[S] n = n at hp
  have he : ∀ t < S, w t = trajWord n t := by
    intro t ht
    apply bit_inj
    rw [bit_trajWord]
    exact (hb t ht).symm
  have hm : Function.minimalPeriod T n = S := by
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hs hp) (le_of_not_gt ?_)
    intro h
    exact (G8.primitive_iff hs hp he).mp hw _ (one_le_minimalPeriod hs hp) h
      Function.iterate_minimalPeriod
  have hg := cycle_gap_le_of_certificate (B := B71) hv gapSumCertificate_B71
    (by omega : 1 ≤ n) hs hp (by omega) (by omega)
  rw [hm] at hg
  rw [(w_congr he).1, wOdd_trajWord]
  exact ⟨hg, cycle_S_eq_ceil (by omega : 1 ≤ n) hs hp (hg.trans_lt half_lt_log_two)⟩

/-- 只需对大周期补上这个估计。 -/
def LargeRecip : Prop :=
  ∀ n S : ℕ, 3 ≤ n → 1 ≤ S → Function.minimalPeriod T n = S →
    120000000000 < oddCount S n → (oddCount S n : ℝ) * oddRecip n < 9 * log 2

theorem G2_of_recip_G24 (hv : BarinaVerified (2^71)) (hr : LargeRecip)
    (h4 : G24 3) : G2 := by
  apply G2_iff_noNontrivialCycle.mpr
  intro n k hn hk hp
  by_contra! h
  let S := Function.minimalPeriod T n
  have hs : 1 ≤ S := one_le_minimalPeriod hk hp
  have hp' : T^[S] n = n := Function.iterate_minimalPeriod
  have hw : WordPrimitive (trajWord n) S := by
    apply (G8.primitive_iff hs hp' (fun _ _ => rfl)).mpr
    intro q hq hlt he
    exact (not_le.mpr hlt) (Function.IsPeriodicPt.minimalPeriod_le hq he)
  have ht : (oddCount S n : ℝ) * cycleDefect S (oddCount S n) < 3 := by
    rcases le_or_gt (oddCount S n) 120000000000 with hsmall | hlarge
    · exact defect_of_barina_small hv hn h.1 h.2 hs hp' hsmall
    · exact defect_of_recip hn rfl (hr n S (by omega) hs rfl hlarge)
  obtain ⟨hd,hc,hq⟩ := (periodic_iff_word hn hs).mp hp'
  have hh := h4 _ _ hs hw hd (by rw [wOdd_trajWord]; exact ht) hc
  rw [hq] at hh
  omega

end Collatz.G2Lambda
