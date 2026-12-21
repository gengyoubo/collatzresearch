import CollatzLean.CycleTail
import CollatzLean.G2StageData

/-! 以 2^55 为下界的独立证书。沿用 CycleCert 与 CycleTail 的壳层递推。
数表由 g3_1/stage2_audit.py 生成，全部整数不等式由内核检查。 -/
namespace Collatz.Stage55
open Finset

def B55 : ℕ := 2 ^ 55

theorem one_le_B55 : 1 ≤ B55 := Nat.one_le_two_pow

/-- 壳层 t 的 J。 -/
def certJAt (t : ℕ) : ℕ := certJ.getD (t - 55) 0

/-- 壳层 t 的 s。 -/
def certSAt (t : ℕ) : ℕ := certS.getD (t - 55) 0

/-- 2ᵘ 以下循环点个数的上界。 -/
def certCumAt (u : ℕ) : ℕ := certCum.getD (u - 55) 0

/-- 壳层 t 的点数上界：t ≥ 55 时为 cum_{t+1} − cum_t，否则为 0。 -/
def certCnt (t : ℕ) : ℕ := if 55 ≤ t then certCumAt (t + 1) - certCumAt t else 0

/-! ## 内核检查 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- t = 55 … 299 每个壳层的证书检查。 -/
theorem cert_shell_checks : ∀ i, i < 245 →
    55 ≤ certSAt (55 + i) ∧ certSAt (55 + i) ≤ 55 + i ∧
    2 * (3 * B55 + 1) ^ certJAt (55 + i) ≤ B55 ^ certJAt (55 + i) * 2 ^ certSAt (55 + i) ∧
    certCumAt (55 + i) + binTailFast (55 + i) (certJAt (55 + i)) +
        certCumAt (certSAt (55 + i)) ≤ certCumAt (55 + i + 1) := by
  decide +kernel

theorem cert_cum_start : certCumAt 55 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 包络的起点：u = 55 … 300 时 cum_u·25ᵘ ≤ 49ᵘ。 -/
theorem cert_cum_envelope : ∀ i, i < 246 →
    certCumAt (55 + i) * 25 ^ (55 + i) ≤ 49 ^ (55 + i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- t < 300 的壳层总权重：Σ cnt_t/(3·2ᵗ) ≤ 3/4，写成整数形式。 -/
theorem cert_weight : ∑ t ∈ range 300, certCnt t * 2 ^ (300 - t) * 4 ≤ 9 * 2 ^ 300 := by
  decide +kernel

/-! ## 证书的可靠性 -/

/-- 由证书检查读出壳层 t 的三条不等式。 -/
theorem cert_shell_at {t : ℕ} (h1 : 55 ≤ t) (h2 : t < 300) :
    55 ≤ certSAt t ∧ certSAt t ≤ t ∧
    2 * (3 * B55 + 1) ^ certJAt t ≤ B55 ^ certJAt t * 2 ^ certSAt t ∧
    certCumAt t + binTail t (certJAt t) + certCumAt (certSAt t) ≤ certCumAt (t + 1) := by
  have hc := cert_shell_checks (t - 55) (by omega)
  rw [show 55 + (t - 55) = t by omega, binTailFast_eq] at hc
  exact hc

/-- **2ᵘ 以下循环点的个数 ≤ cum_u**（u = 55 … 300）。 -/
theorem cycBelow_le_certCum : ∀ u, 55 ≤ u → u ≤ 300 →
    (cycBelow B55 (2 ^ u)).card ≤ certCumAt u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h
      have h0 : (cycBelow B55 (2 ^ 55)).card = 0 := cycBelow_card_eq_zero le_rfl
      rw [cert_cum_start, h0]
    · obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
      obtain ⟨hs1, hs2, hs, hcum⟩ := cert_shell_at (t := t) (by omega) (by omega)
      have hA_t := ih t (by omega) (by omega) (by omega)
      have hA_s := ih (certSAt t) (by omega) hs1 (by omega)
      have hshell := cycShell_card_le (t := t) one_le_B55 hs
      have hsucc := cycBelow_card_succ_le B55 t
      omega

/-- **t < 300 时壳层 t 的循环点个数 ≤ cnt_t。** -/
theorem cycShell_le_certCnt {t : ℕ} (ht : t < 300) : (cycShell B55 t).card ≤ certCnt t := by
  unfold certCnt
  by_cases h55 : 55 ≤ t
  · rw [ite_eq_left h55]
    obtain ⟨hs1, hs2, hs, hcum⟩ := cert_shell_at h55 ht
    have hA_s := cycBelow_le_certCum (certSAt t) hs1 (by omega)
    have hshell := cycShell_card_le (t := t) one_le_B55 hs
    omega
  · rw [ite_eq_right h55]
    have hle : 2 ^ (t + 1) ≤ B55 := by
      unfold B55
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 := cycBelow_card_eq_zero hle
    have hsub := Finset.card_le_card (cycShell_subset_cycBelow B55 t)
    omega

set_option maxRecDepth 100000 in
theorem B55_pow_five : (3 * B55 + 1) ^ 5 ≤ 2 ^ 8 * B55 ^ 5 := by decide +kernel

/-- 尾部壳层引理的条件：2·(3B+1)^{J(t)} ≤ B^{J(t)}·2^{t−2}。 -/
theorem tail_hs {t : ℕ} (ht : 3 ≤ t) :
    2 * (3 * B55 + 1) ^ tailJ t ≤ B55 ^ tailJ t * 2 ^ (t - 2) := by
  unfold tailJ
  obtain ⟨m, hm⟩ : ∃ m, (t - 3) / 8 = m := ⟨_, rfl⟩
  have hm8 : 8 * m + 1 ≤ t - 2 := by omega
  rw [hm]
  calc 2 * (3 * B55 + 1) ^ (5 * m) = 2 * ((3 * B55 + 1) ^ 5) ^ m := by rw [pow_mul]
    _ ≤ 2 * (2 ^ 8 * B55 ^ 5) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left B55_pow_five m)
    _ = B55 ^ (5 * m) * 2 ^ (8 * m + 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring
    _ ≤ B55 ^ (5 * m) * 2 ^ (t - 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hm8)

/-- **包络**：对所有 u，#(2ᵘ 以下循环点)·25ᵘ ≤ 49ᵘ。 -/
theorem cycBelow_envelope : ∀ u, (cycBelow B55 (2 ^ u)).card * 25 ^ u ≤ 49 ^ u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases hu : u ≤ 300
    · by_cases h55 : 55 ≤ u
      · have h1 := cycBelow_le_certCum u h55 hu
        have h2 := cert_cum_envelope (u - 55) (by omega)
        rw [show 55 + (u - 55) = u by omega] at h2
        exact le_trans (Nat.mul_le_mul_right _ h1) h2
      · have hle : 2 ^ u ≤ B55 := by
          unfold B55
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [cycBelow_card_eq_zero hle, zero_mul]
        exact Nat.zero_le _
    · obtain ⟨w, rfl⟩ : ∃ w, u = w + 3 := ⟨u - 3, by omega⟩
      have ht : 300 ≤ w + 2 := by omega
      have hA2 := ih (w + 2) (by omega)
      have hA0 := ih w (by omega)
      have hshell := cycShell_card_le (t := w + 2) one_le_B55 (tail_hs (t := w + 2) (by omega))
      rw [show w + 2 - 2 = w by omega] at hshell
      have hsucc := cycBelow_card_succ_le B55 (w + 2)
      rw [show w + 2 + 1 = w + 3 by omega] at hsucc
      have hbt := tail_binTail ht
      rw [show w + 2 + 1 = w + 3 by omega, show w + 2 - 2 = w by omega] at hbt
      calc (cycBelow B55 (2 ^ (w + 3))).card * 25 ^ (w + 3)
          ≤ ((cycBelow B55 (2 ^ (w + 2))).card + binTail (w + 2) (tailJ (w + 2)) +
              (cycBelow B55 (2 ^ w)).card) * 25 ^ (w + 3) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 25 * ((cycBelow B55 (2 ^ (w + 2))).card * 25 ^ (w + 2)) +
              binTail (w + 2) (tailJ (w + 2)) * 25 ^ (w + 3) +
              15625 * ((cycBelow B55 (2 ^ w)).card * 25 ^ w) := by ring
        _ ≤ 25 * 49 ^ (w + 2) + 41999 * 49 ^ w + 15625 * 49 ^ w :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 25 hA2) hbt)
              (Nat.mul_le_mul_left 15625 hA0)
        _ = 49 ^ (w + 3) := by ring

/-- 有限部分的权重：Σ_{t<T₀} c_t/(3·2ᵗ) ≤ 3/4，由整数不等式 Σ c_t·2^{T₀−t}·4 ≤ 9·2^{T₀} 得到。 -/
theorem weight_le_of_nat (T0 : ℕ) (c : ℕ → ℕ)
    (h : ∑ t ∈ range T0, c t * 2 ^ (T0 - t) * 4 ≤ 9 * 2 ^ T0) :
    ∑ t ∈ range T0, (c t : ℝ) / (3 * 2 ^ t) ≤ 3 / 4 := by
  have hR : ∑ t ∈ range T0, (c t : ℝ) * 2 ^ (T0 - t) * 4 ≤ 9 * 2 ^ T0 := by exact_mod_cast h
  have key : ∀ t ∈ range T0, (c t : ℝ) / (3 * 2 ^ t) =
      ((c t : ℝ) * 2 ^ (T0 - t) * 4) / (12 * 2 ^ T0) := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    have e : (2 : ℝ) ^ T0 = 2 ^ t * 2 ^ (T0 - t) := by
      rw [← pow_add, Nat.add_sub_cancel' ht'.le]
    rw [e, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.sum_div, div_le_iff₀ (by positivity)]
  linarith

end Collatz.Stage55
