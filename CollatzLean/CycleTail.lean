import CollatzLean.CycleCert

/-!
# 第 2c 层（三）：无限尾部与 `GapSumCertificate (2⁷¹) (1/2)`

* **包络**（`cycBelow_envelope`）：对所有 u，#(2ᵘ 以下循环点)·25ᵘ ≤ 49ᵘ。
  u ≤ 300 由证书得到；u > 300 时对 t = u − 1 用壳层引理（J = 5·⌊(t−3)/8⌋，s = t − 2），
  二项式尾和用 Chernoff 上界 `binTail_chernoff`，数值部分 `tailR` 每 8 步归纳一次。
* **分层求和**（`sum_inv_le_shells`）：Σ_{x∈P} 1/(3x) ≤ Σ_t #(壳层 t 的循环点)/(3·2ᵗ)。
* t < 300 的壳层贡献 ≤ 2/5（证书），t ≥ 300 的贡献 ≤ (98/3)·(49/50)³⁰⁰ ≤ 1/10（包络 + 几何级数）。

于是 `gapSumCertificate_B71 : GapSumCertificate (2⁷¹) (1/2)`，再加上 1/2 < ln 2，得到最终定理
`barina_minimal_cycle_S_eq_ceil`：**只假设 Bařina 对 2⁷¹ 以下的验证，每个非平凡循环按最小周期
满足 S = ⌈R·log₂3⌉。**
-/

namespace Collatz

open Finset Real

/-! ## 尾部的数值不等式 -/

/-- 尾部用的 J(t) = 5·⌊(t − 3)/8⌋。 -/
def tailJ (t : ℕ) : ℕ := 5 * ((t - 3) / 8)

theorem tailJ_lt {t : ℕ} (ht : 3 ≤ t) : tailJ t < t := by
  unfold tailJ
  omega

set_option maxRecDepth 100000 in
theorem B71_pow_five : (3 * B71 + 1) ^ 5 ≤ 2 ^ 8 * B71 ^ 5 := by decide +kernel

/-- 尾部壳层引理的条件：2·(3B+1)^{J(t)} ≤ B^{J(t)}·2^{t−2}。 -/
theorem tail_hs {t : ℕ} (ht : 3 ≤ t) :
    2 * (3 * B71 + 1) ^ tailJ t ≤ B71 ^ tailJ t * 2 ^ (t - 2) := by
  unfold tailJ
  obtain ⟨m, hm⟩ : ∃ m, (t - 3) / 8 = m := ⟨_, rfl⟩
  have hm8 : 8 * m + 1 ≤ t - 2 := by omega
  rw [hm]
  calc 2 * (3 * B71 + 1) ^ (5 * m) = 2 * ((3 * B71 + 1) ^ 5) ^ m := by rw [pow_mul]
    _ ≤ 2 * (2 ^ 8 * B71 ^ 5) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left B71_pow_five m)
    _ = B71 ^ (5 * m) * 2 ^ (8 * m + 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring
    _ ≤ B71 ^ (5 * m) * 2 ^ (t - 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hm8)

/-- 尾部数值不等式 R(t)：5ᵗ·25ᵗ⁺¹ ≤ 41999·49^{t−2}·3^{J+1}·2^{t−J−1}，J = J(t)。
这里 41999 = 49³ − 25·49² − 25³。 -/
def tailR (t : ℕ) : Prop :=
  5 ^ t * 25 ^ (t + 1) ≤ 41999 * 49 ^ (t - 2) * (3 ^ (tailJ t + 1) * 2 ^ (t - tailJ t - 1))

theorem ratio_eight : 5 ^ 8 * 25 ^ 8 ≤ 49 ^ 8 * 3 ^ 5 * 2 ^ 3 := by decide +kernel

theorem tailR_step {t : ℕ} (ht : 300 ≤ t) (h : tailR t) : tailR (t + 8) := by
  unfold tailR at *
  have hJ : tailJ (t + 8) = tailJ t + 5 := by
    unfold tailJ
    omega
  have hJt := tailJ_lt (show 3 ≤ t by omega)
  rw [hJ]
  have e1 : t + 8 - 2 = (t - 2) + 8 := by omega
  have e2 : t + 8 - (tailJ t + 5) - 1 = (t - tailJ t - 1) + 3 := by omega
  rw [e1, e2]
  calc 5 ^ (t + 8) * 25 ^ (t + 8 + 1) = (5 ^ t * 25 ^ (t + 1)) * (5 ^ 8 * 25 ^ 8) := by ring
    _ ≤ (41999 * 49 ^ (t - 2) * (3 ^ (tailJ t + 1) * 2 ^ (t - tailJ t - 1))) *
          (49 ^ 8 * 3 ^ 5 * 2 ^ 3) := Nat.mul_le_mul h ratio_eight
    _ = 41999 * 49 ^ (t - 2 + 8) * (3 ^ (tailJ t + 5 + 1) * 2 ^ (t - tailJ t - 1 + 3)) := by
        ring

set_option maxRecDepth 100000 in
theorem tailR_base : ∀ r, r < 8 → tailR (300 + r) := by
  unfold tailR tailJ
  decide +kernel

theorem tailR_all {t : ℕ} (ht : 300 ≤ t) : tailR t := by
  have key : ∀ q r, r < 8 → tailR (300 + r + 8 * q) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      rw [Nat.mul_zero, Nat.add_zero]
      exact tailR_base r hr
    | succ q ih =>
      intro r hr
      have := tailR_step (by omega) (ih r hr)
      rwa [show 300 + r + 8 * q + 8 = 300 + r + 8 * (q + 1) by ring] at this
  have := key ((t - 300) / 8) ((t - 300) % 8) (Nat.mod_lt _ (by norm_num))
  rwa [show 300 + (t - 300) % 8 + 8 * ((t - 300) / 8) = t by omega] at this

/-- 尾部的二项式尾和：binTail(t, J(t))·25ᵗ⁺¹ ≤ 41999·49^{t−2}。 -/
theorem tail_binTail {t : ℕ} (ht : 300 ≤ t) :
    binTail t (tailJ t) * 25 ^ (t + 1) ≤ 41999 * 49 ^ (t - 2) := by
  have hJ := tailJ_lt (show 3 ≤ t by omega)
  have hc := binTail_chernoff hJ
  have hR := tailR_all ht
  unfold tailR at hR
  have hX : 0 < 3 ^ (tailJ t + 1) * 2 ^ (t - tailJ t - 1) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hX
  calc binTail t (tailJ t) * 25 ^ (t + 1) * (3 ^ (tailJ t + 1) * 2 ^ (t - tailJ t - 1))
      = (3 ^ (tailJ t + 1) * 2 ^ (t - tailJ t - 1) * binTail t (tailJ t)) * 25 ^ (t + 1) := by
        ring
    _ ≤ 5 ^ t * 25 ^ (t + 1) := Nat.mul_le_mul_right _ hc
    _ ≤ 41999 * 49 ^ (t - 2) * (3 ^ (tailJ t + 1) * 2 ^ (t - tailJ t - 1)) := hR

/-! ## 包络 -/

/-- **包络**：对所有 u，#(2ᵘ 以下循环点)·25ᵘ ≤ 49ᵘ。 -/
theorem cycBelow_envelope : ∀ u, (cycBelow B71 (2 ^ u)).card * 25 ^ u ≤ 49 ^ u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases hu : u ≤ 300
    · by_cases h71 : 71 ≤ u
      · have h1 := cycBelow_le_certCum u h71 hu
        have h2 := cert_cum_envelope (u - 71) (by omega)
        rw [show 71 + (u - 71) = u by omega] at h2
        exact le_trans (Nat.mul_le_mul_right _ h1) h2
      · have hle : 2 ^ u ≤ B71 := by
          unfold B71
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [cycBelow_card_eq_zero hle, zero_mul]
        exact Nat.zero_le _
    · obtain ⟨w, rfl⟩ : ∃ w, u = w + 3 := ⟨u - 3, by omega⟩
      have ht : 300 ≤ w + 2 := by omega
      have hA2 := ih (w + 2) (by omega)
      have hA0 := ih w (by omega)
      have hshell := cycShell_card_le (t := w + 2) one_le_B71 (tail_hs (t := w + 2) (by omega))
      rw [show w + 2 - 2 = w by omega] at hshell
      have hsucc := cycBelow_card_succ_le B71 (w + 2)
      rw [show w + 2 + 1 = w + 3 by omega] at hsucc
      have hbt := tail_binTail ht
      rw [show w + 2 + 1 = w + 3 by omega, show w + 2 - 2 = w by omega] at hbt
      calc (cycBelow B71 (2 ^ (w + 3))).card * 25 ^ (w + 3)
          ≤ ((cycBelow B71 (2 ^ (w + 2))).card + binTail (w + 2) (tailJ (w + 2)) +
              (cycBelow B71 (2 ^ w)).card) * 25 ^ (w + 3) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 25 * ((cycBelow B71 (2 ^ (w + 2))).card * 25 ^ (w + 2)) +
              binTail (w + 2) (tailJ (w + 2)) * 25 ^ (w + 3) +
              15625 * ((cycBelow B71 (2 ^ w)).card * 25 ^ w) := by ring
        _ ≤ 25 * 49 ^ (w + 2) + 41999 * 49 ^ w + 15625 * 49 ^ w :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 25 hA2) hbt)
              (Nat.mul_le_mul_left 15625 hA0)
        _ = 49 ^ (w + 3) := by ring

/-- 壳层 t 的循环点个数 ≤ (49/25)ᵗ⁺¹（实数形式）。 -/
theorem cycShell_le_envelope (t : ℕ) : ((cycShell B71 t).card : ℝ) ≤ (49 / 25 : ℝ) ^ (t + 1) := by
  have h1 := Finset.card_le_card (cycShell_subset_cycBelow B71 t)
  have h2 := cycBelow_envelope (t + 1)
  have h3 : (cycShell B71 t).card * 25 ^ (t + 1) ≤ 49 ^ (t + 1) :=
    le_trans (Nat.mul_le_mul_right _ h1) h2
  have h4 : ((cycShell B71 t).card : ℝ) * 25 ^ (t + 1) ≤ 49 ^ (t + 1) := by exact_mod_cast h3
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact h4

/-! ## 分层求和 -/

/-- Σ_{x∈P} 1/(3x) ≤ Σ_{t<n} #(壳层 t 的循环点)/(3·2ᵗ)，只要 P 中都是循环点且都 < 2ⁿ。 -/
theorem sum_inv_le_shells {B : ℕ} (P : Finset ℕ) (hP : ∀ x ∈ P, OnCycleAbove B x) (n : ℕ)
    (hn : ∀ x ∈ P, x < 2 ^ n) :
    ∑ x ∈ P, (1 : ℝ) / (3 * (x : ℝ)) ≤
      ∑ t ∈ range n, ((cycShell B t).card : ℝ) / (3 * 2 ^ t) := by
  have hmaps : ∀ x ∈ P, Nat.log 2 x ∈ range n := by
    intro x hx
    have hx1 := (hP x hx).1
    exact Finset.mem_range.2 (Nat.log_lt_of_lt_pow (by omega) (hn x hx))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro t _
  have hsub : P.filter (fun x => Nat.log 2 x = t) ⊆ cycShell B t := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx1 := (hP x hx.1).1
    rw [mem_cycShell]
    refine ⟨?_, ?_, hP x hx.1⟩
    · rw [← hx.2]
      exact Nat.pow_log_le_self 2 (by omega)
    · rw [← hx.2]
      exact Nat.lt_pow_succ_log_self (by norm_num) x
  calc ∑ x ∈ P.filter (fun x => Nat.log 2 x = t), (1 : ℝ) / (3 * (x : ℝ))
      ≤ ∑ x ∈ P.filter (fun x => Nat.log 2 x = t), (1 : ℝ) / (3 * 2 ^ t) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := Finset.mem_filter.1 hx
        have hx1 := (hP x hx'.1).1
        have hle : (2 : ℝ) ^ t ≤ x := by
          rw [← hx'.2]
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = ((P.filter (fun x => Nat.log 2 x = t)).card : ℝ) / (3 * 2 ^ t) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((cycShell B t).card : ℝ) / (3 * 2 ^ t) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_le_card hsub

/-- 有限部分的权重：Σ_{t<T₀} c_t/(3·2ᵗ) ≤ 2/5，由整数不等式 Σ c_t·2^{T₀−t}·5 ≤ 6·2^{T₀} 得到。 -/
theorem weight_le_of_nat (T0 : ℕ) (c : ℕ → ℕ)
    (h : ∑ t ∈ range T0, c t * 2 ^ (T0 - t) * 5 ≤ 6 * 2 ^ T0) :
    ∑ t ∈ range T0, (c t : ℝ) / (3 * 2 ^ t) ≤ 2 / 5 := by
  have hR : ∑ t ∈ range T0, (c t : ℝ) * 2 ^ (T0 - t) * 5 ≤ 6 * 2 ^ T0 := by exact_mod_cast h
  have key : ∀ t ∈ range T0, (c t : ℝ) / (3 * 2 ^ t) =
      ((c t : ℝ) * 2 ^ (T0 - t) * 5) / (15 * 2 ^ T0) := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    have e : (2 : ℝ) ^ T0 = 2 ^ t * 2 ^ (T0 - t) := by
      rw [← pow_add, Nat.add_sub_cancel' ht'.le]
    rw [e, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.sum_div, div_le_iff₀ (by positivity)]
  linarith

/-- 尾部的权重：Σ_{T₀≤t<n} (49/25)ᵗ⁺¹/(3·2ᵗ) ≤ 1/10，只要 98·10·49^{T₀} ≤ 3·50^{T₀}。 -/
theorem tail_weight_le (T0 n : ℕ) (h : 98 * 10 * 49 ^ T0 ≤ 3 * 50 ^ T0) :
    ∑ t ∈ Ico T0 n, (49 / 25 : ℝ) ^ (t + 1) / (3 * 2 ^ t) ≤ 1 / 10 := by
  have hR : (98 : ℝ) * 10 * 49 ^ T0 ≤ 3 * 50 ^ T0 := by exact_mod_cast h
  have key : ∀ t ∈ Ico T0 n, (49 / 25 : ℝ) ^ (t + 1) / (3 * 2 ^ t) = 49 / 75 * (49 / 50) ^ t := by
    intro t _
    have h2 : (49 / 25 : ℝ) ^ t = (49 / 50) ^ t * 2 ^ t := by
      rw [← mul_pow]
      norm_num
    rw [div_eq_iff (by positivity), pow_succ, h2]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
  have hgeom := geom_sum_Ico_le_of_lt_one (m := T0) (n := n)
    (show (0 : ℝ) ≤ 49 / 50 by norm_num) (show (49 / 50 : ℝ) < 1 by norm_num)
  have hpow : (49 / 50 : ℝ) ^ T0 = 49 ^ T0 / 50 ^ T0 := div_pow _ _ _
  have h50 : (0 : ℝ) < 50 ^ T0 := by positivity
  have hq : (49 / 50 : ℝ) ^ T0 ≤ 3 / 980 := by
    rw [hpow, div_le_div_iff₀ h50 (by norm_num)]
    linarith
  calc 49 / 75 * ∑ t ∈ Ico T0 n, (49 / 50 : ℝ) ^ t
      ≤ 49 / 75 * ((49 / 50) ^ T0 / (1 - 49 / 50)) :=
        mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ 49 / 75 * ((3 / 980) / (1 - 49 / 50)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq (by norm_num)) (by norm_num)
    _ = 1 / 10 := by norm_num

/-! ## 证书与最终定理 -/

set_option maxRecDepth 100000 in
theorem tail_numeric : 98 * 10 * 49 ^ 300 ≤ 3 * 50 ^ 300 := by decide +kernel

/-- **第 2c 层：B = 2⁷¹ 时的有限证书成立，W = 1/2。** -/
theorem gapSumCertificate_B71 : GapSumCertificate B71 (1 / 2) := by
  intro P hP
  obtain ⟨n0, hn0⟩ := Finset.exists_nat_subset_range P
  have hn : ∀ x ∈ P, x < 2 ^ max n0 300 := by
    intro x hx
    have h1 := Finset.mem_range.1 (hn0 hx)
    have h2 : max n0 300 < 2 ^ max n0 300 := Nat.lt_two_pow_self (n := max n0 300)
    have h3 : n0 ≤ max n0 300 := le_max_left _ _
    exact lt_of_lt_of_le h1 (h3.trans h2.le)
  have hshells := sum_inv_le_shells P (fun x hx => (hP x hx).2) (max n0 300) hn
  rw [← Finset.sum_range_add_sum_Ico _ (le_max_right n0 300)] at hshells
  have hfin : ∑ t ∈ range 300, ((cycShell B71 t).card : ℝ) / (3 * 2 ^ t) ≤ 2 / 5 := by
    refine le_trans (Finset.sum_le_sum (fun t ht => ?_)) (weight_le_of_nat 300 certCnt cert_weight)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast cycShell_le_certCnt (Finset.mem_range.1 ht)
  have htail : ∑ t ∈ Ico 300 (max n0 300), ((cycShell B71 t).card : ℝ) / (3 * 2 ^ t) ≤ 1 / 10 := by
    refine le_trans (Finset.sum_le_sum (fun t _ => ?_)) (tail_weight_le 300 _ tail_numeric)
    exact div_le_div_of_nonneg_right (cycShell_le_envelope t) (by positivity)
  linarith

theorem half_lt_log_two : (1 : ℝ) / 2 < log 2 := by
  have h := Real.log_two_gt_d9
  norm_num at h
  linarith

/-- **最终定理（单个循环）**：只假设 Bařina 对 2⁷¹ 以下的验证，每个非平凡循环按最小周期
S 满足 S = ⌈R·log₂3⌉，其中 R 是一个周期内的奇数步数。 -/
theorem barina_minimal_cycle_S_eq_ceil {n k : ℕ} (hB : BarinaVerified (2 ^ 71))
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n) (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    (Function.minimalPeriod T n : ℤ) =
      ⌈(oddCount (Function.minimalPeriod T n) n : ℝ) * logb 2 3⌉ :=
  minimal_cycle_S_eq_ceil (B := B71) hB gapSumCertificate_B71 half_lt_log_two hn hk hper hn1 hn2

/-- **最终定理（求和形式）**：只假设 Bařina 对 2⁷¹ 以下的验证，任意有限个不同的非平凡循环
（以各自的最小元素表示）按最小周期计算的 Σ (S·ln2 − R·ln3) ≤ 1/2 < ln 2。 -/
theorem barina_cycles_gap_sum_le {M : Finset ℕ} (hB : BarinaVerified (2 ^ 71))
    (hM : ∀ m ∈ M, 1 ≤ m ∧ m ≠ 1 ∧ m ≠ 2 ∧ (∃ k, 1 ≤ k ∧ T^[k] m = m) ∧
      ∀ t, m ≤ T^[t] m) :
    ∑ m ∈ M, ((Function.minimalPeriod T m : ℝ) * log 2 -
        oddCount (Function.minimalPeriod T m) m * log 3) ≤ 1 / 2 :=
  cycles_gap_sum_le_of_certificate (B := B71) hB gapSumCertificate_B71 M hM

end Collatz
