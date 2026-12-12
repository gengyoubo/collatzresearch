import CollatzLean.CycleCount
import CollatzLean.BarinaCertData

/-!
# 第 2c 层（二）：B = 2⁷¹ 时 t < 300 壳层的有限证书

数据在 `BarinaCertData.lean`（由 `g3_1/barina_cycle_cert.py` 生成）。对 t = 71 … 299，
证书给出 J_t、s_t 和 cum_u（2ᵘ 以下循环点个数的上界），内核检查

  71 ≤ s_t ≤ t，2·(3B+1)^{J_t} ≤ B^{J_t}·2^{s_t}，cum_t + binTail(t, J_t) + cum_{s_t} ≤ cum_{t+1}。

再由壳层引理 `cycShell_card_le` 按 t 归纳得到 #(2ᵘ 以下循环点) ≤ cum_u（`cycBelow_le_certCum`），
以及每个壳层的点数 ≤ cum_{t+1} − cum_t（`cycShell_le_certCnt`）。

所有数值检查都是自然数不等式，用 `decide +kernel` 在内核中完成，不用 `native_decide`。
二项式尾和用 `binTailFast`（从 C(t,t) 往下乘除）计算，并证明它等于 `binTail`。
-/

namespace Collatz

open Finset BarinaCert

/-- Bařina 验证的界 B = 2⁷¹。 -/
def B71 : ℕ := 2 ^ 71

theorem one_le_B71 : 1 ≤ B71 := Nat.one_le_two_pow

/-- 壳层 t 的 J。 -/
def certJAt (t : ℕ) : ℕ := certJ.getD (t - 71) 0

/-- 壳层 t 的 s。 -/
def certSAt (t : ℕ) : ℕ := certS.getD (t - 71) 0

/-- 2ᵘ 以下循环点个数的上界。 -/
def certCumAt (u : ℕ) : ℕ := certCum.getD (u - 71) 0

/-- 壳层 t 的点数上界：t ≥ 71 时为 cum_{t+1} − cum_t，否则为 0。 -/
def certCnt (t : ℕ) : ℕ := if 71 ≤ t then certCumAt (t + 1) - certCumAt t else 0

/-! ## 快速计算二项式尾和 -/

/-- 从 c = C(t, j) 出发往下累加 n 项：C(t, j) + C(t, j−1) + …。 -/
def chooseDown (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, j, c => c + chooseDown t n (j - 1) (c * j / (t + 1 - j))

/-- `binTail` 的快速版本。 -/
def binTailFast (t J : ℕ) : ℕ := chooseDown t (t - J) t 1

theorem choose_pred_eq {t j : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    t.choose j * j / (t + 1 - j) = t.choose (j - 1) := by
  have h := Nat.choose_succ_right_eq t (j - 1)
  rw [Nat.sub_add_cancel hj1, show t - (j - 1) = t + 1 - j by omega] at h
  rw [h, Nat.mul_div_cancel _ (by omega)]

theorem chooseDown_eq (t : ℕ) : ∀ n j, n ≤ j → j ≤ t →
    chooseDown t n j (t.choose j) = ∑ i ∈ range n, t.choose (j - i) := by
  intro n
  induction n with
  | zero => intro j _ _; simp [chooseDown]
  | succ n ih =>
    intro j hnj hjt
    rw [chooseDown, choose_pred_eq (by omega) hjt, ih (j - 1) (by omega) (by omega),
      Finset.sum_range_succ']
    have hs : ∑ i ∈ range n, t.choose (j - 1 - i) = ∑ i ∈ range n, t.choose (j - (i + 1)) :=
      Finset.sum_congr rfl (fun i _ => by rw [Nat.sub_sub, Nat.add_comm 1 i])
    rw [hs, Nat.sub_zero]
    omega

theorem binTailFast_eq (t J : ℕ) : binTailFast t J = binTail t J := by
  have h := chooseDown_eq t (t - J) t (by omega) le_rfl
  rw [Nat.choose_self] at h
  exact h

/-! ## 内核检查 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- t = 71 … 299 每个壳层的证书检查。 -/
theorem cert_shell_checks : ∀ i, i < 229 →
    71 ≤ certSAt (71 + i) ∧ certSAt (71 + i) ≤ 71 + i ∧
    2 * (3 * B71 + 1) ^ certJAt (71 + i) ≤ B71 ^ certJAt (71 + i) * 2 ^ certSAt (71 + i) ∧
    certCumAt (71 + i) + binTailFast (71 + i) (certJAt (71 + i)) +
        certCumAt (certSAt (71 + i)) ≤ certCumAt (71 + i + 1) := by
  decide +kernel

theorem cert_cum_start : certCumAt 71 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 包络的起点：u = 71 … 300 时 cum_u·25ᵘ ≤ 49ᵘ。 -/
theorem cert_cum_envelope : ∀ i, i < 230 →
    certCumAt (71 + i) * 25 ^ (71 + i) ≤ 49 ^ (71 + i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- t < 300 的壳层总权重：Σ cnt_t/(3·2ᵗ) ≤ 2/5，写成整数形式。 -/
theorem cert_weight : ∑ t ∈ range 300, certCnt t * 2 ^ (300 - t) * 5 ≤ 6 * 2 ^ 300 := by
  decide +kernel

/-! ## 证书的可靠性 -/

/-- 由证书检查读出壳层 t 的三条不等式。 -/
theorem cert_shell_at {t : ℕ} (h1 : 71 ≤ t) (h2 : t < 300) :
    71 ≤ certSAt t ∧ certSAt t ≤ t ∧
    2 * (3 * B71 + 1) ^ certJAt t ≤ B71 ^ certJAt t * 2 ^ certSAt t ∧
    certCumAt t + binTail t (certJAt t) + certCumAt (certSAt t) ≤ certCumAt (t + 1) := by
  have hc := cert_shell_checks (t - 71) (by omega)
  rw [show 71 + (t - 71) = t by omega, binTailFast_eq] at hc
  exact hc

/-- **2ᵘ 以下循环点的个数 ≤ cum_u**（u = 71 … 300）。 -/
theorem cycBelow_le_certCum : ∀ u, 71 ≤ u → u ≤ 300 →
    (cycBelow B71 (2 ^ u)).card ≤ certCumAt u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h
      have h0 : (cycBelow B71 (2 ^ 71)).card = 0 := cycBelow_card_eq_zero le_rfl
      rw [cert_cum_start, h0]
    · obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
      obtain ⟨hs1, hs2, hs, hcum⟩ := cert_shell_at (t := t) (by omega) (by omega)
      have hA_t := ih t (by omega) (by omega) (by omega)
      have hA_s := ih (certSAt t) (by omega) hs1 (by omega)
      have hshell := cycShell_card_le (t := t) one_le_B71 hs
      have hsucc := cycBelow_card_succ_le B71 t
      omega

/-- **t < 300 时壳层 t 的循环点个数 ≤ cnt_t。** -/
theorem cycShell_le_certCnt {t : ℕ} (ht : t < 300) : (cycShell B71 t).card ≤ certCnt t := by
  unfold certCnt
  by_cases h71 : 71 ≤ t
  · rw [if_pos h71]
    obtain ⟨hs1, hs2, hs, hcum⟩ := cert_shell_at h71 ht
    have hA_s := cycBelow_le_certCum (certSAt t) hs1 (by omega)
    have hshell := cycShell_card_le (t := t) one_le_B71 hs
    omega
  · rw [if_neg h71]
    have hle : 2 ^ (t + 1) ≤ B71 := by
      unfold B71
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 := cycBelow_card_eq_zero hle
    have hsub := Finset.card_le_card (cycShell_subset_cycBelow B71 t)
    omega

end Collatz
