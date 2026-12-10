import Mathlib
import CollatzLean.G4Small

/-!
# G4 的无条件中间引理与 Corvaja–Zannier 归约

记 D = 2^S − 3^R（3^R < 2^S），E(D) = Σ_{p ∣ D} (v_p(D) − 1)·ln p，
按截断 P 拆成 E_small（p ≤ P，`excessSmall`）与 E_large（p > P，`excessLarge`），见 `G4Small.lean`。

本文件包含两类内容。**外部假设**写成 `def … : Prop`，不当作定理使用，处理方式同 `YuBound`、`RhinBound`。
**无条件引理**的证明只用 Mathlib。

## 外部假设

* `EvertseGyory`：∃ C > 0，对 5 ≤ p、3^R < 2^S ≤ (16/5)^R，
  v_p(2^S − 3^R)·ln p ≤ C·(p / ln p)·ln(pR)。
  这是报告给出的 Evertse–Győry 型 p 进界。Mathlib 没有这一理论，本文件也没有核对原文。
* `CorvajaZannier23`：∀ η > 0 ∃ C，对乘法无关的 U = 3^{−r}2^s、V = 3^{−r'}2^{s'}
  （即叉积 rs' − sr' ≠ 0），ln gcd(num(U − 1), num(V − 1)) ≤ η·max(|r|+|s|, |r'|+|s'|) + C。
  这里用指数向量的 ℓ¹ 范数代替高度 h，因为 h(3^{−r}2^s) ≤ (|r| + |s|)·ln 3，
  所以 Corvaja–Zannier 的原始形式（η 换成 η/ln 3）蕴含这里的形式。
  gcd 包含 p = 2、3 的部分，它与 Corvaja–Zannier 的 lgcd 至多差 O(ln max h)（升幂引理），被 ηh 吸收。

## 无条件引理

1. 素数和：`sum_prime_div_log_le`：Σ_{p ≤ P} p / ln p ≤ 16·P² / ln²P（P ≥ 2，用 primorial ≤ 4^P）。
2. 小质数部分：`excessSmall_le_of_EG`（显式界），以及
   `excessSmall_sqrt_of_EG`：在 `EvertseGyory` 下，P = ⌊√R·(ln R)^{1/2−η}⌋（0 < η ≤ 1/2）时 E_small = o(R)。
3. divisor packing：q_L = ∏_{p > P, p² ∣ D} p^{v_p(D)−1}（`qL`）满足
   rad(q_L) = ∏_{p > P, p² ∣ D} p（`radical_qL`）、q_L·rad(q_L) ∣ D（`packM_dvd`）、ln q_L = E_large（`log_qL`）。
4. 格论：
   * Λ_M = ker(ℤ² → (ℤ/M)^×，(r, s) ↦ 3^{−r}2^s)（`LambdaM`），
     (r, s) ∈ Λ_M ⇔ M ∣ num(3^{−r}2^s − 1)（`mem_LambdaM_iff`），
     [ℤ² : Λ_M] = |像|（`index_LambdaM_eq`），像 = ⟨2, 3⟩ ⊆ (ℤ/M)^×（`mem_range_phiM_iff`）。
   * `lattice_basis`：设 Λ ⊆ ℤ² 的指数 N 有限，u₀ 本原，d 是使 d·u₀ ∈ Λ 的最小正整数，u = d·u₀
     （即 u 是 Λ 在 u₀ 射线上的本原向量）。则存在 w ∈ Λ，使 {u, w} 是 Λ 的基，0 < u × w ≤ N，
     并且 4|u|²|w|² ≤ |u|⁴ + 4N²，即 |w| ≤ |u|/2 + N/|u|。
     证明不用 Smith 标准形：先用鸽笼原理在 [0, d) × [0, ⌊N/d⌋] 个点中找两个同陪集的点，
     得到 0 < |u × w| ≤ N；再取 u × w 最小的正值得到基；最后沿 u 方向约化 w。

## 归约（以 `CorvajaZannier23` 为假设）

* `index_large_of_CZ`：对任意 c > 0、K ≥ 0，R 足够大时，只要 M ∣ 2^S − 3^R、ln M ≥ cR（S ≤ 2R），
  就有 [ℤ² : Λ_M] > K·R²。
* `index_packM_large_of_CZ`：取 M = q_L·rad(q_L)：E_large ≥ cR ⇒ [ℤ² : Λ_M] > K·R²。
* `tendsto_index_packM_of_CZ`：沿任意满足 E_large ≥ cR 的序列（R → ∞），
  |⟨2, 3⟩ mod q_L·rad q_L| / R² → ∞。

证明：(R, S) ∈ Λ_M。取 Λ_M 在 (R, S) 射线上的本原向量 u。由 M ∣ num(u) ≠ 0 与 |num(u)| ≤ 3^{|u|₁}，
得 |u|₁ ≥ cR/2；另一方面 |u|₁ ≤ R + S ≤ 3R。若指数 N ≤ K·R²，`lattice_basis` 给出 w，满足 |w|₁ = O(R)，
且 u、w 线性无关，M ∣ gcd(num u, num w)。代入 Corvaja–Zannier（η = c/(2B)），得 cR ≤ cR/2 + C，
R 大时矛盾。

这**不是** G4 的等价重述：它只给潜在反例加了一个必要条件（⟨2, 3⟩ 模一个大因子的联合阶超过二次）。
目前没有已知定理排除这种情况，所以这里**没有**得到 G4。

**已写入 Lean（待 CI 编译确认）。**
-/

namespace Collatz

open Finset

/-! ## 0. 区域与 D 的基本事实 -/

theorem lg_one_le_S {R S : ℕ} (hlt : 3 ^ R < 2 ^ S) : 1 ≤ S := by
  rcases Nat.eq_zero_or_pos S with h | h
  · subst h
    have := pow_pos (by norm_num : 0 < 3) R
    rw [pow_zero] at hlt
    omega
  · exact h

theorem lg_region_pos {R S : ℕ} (hlt : 3 ^ R < 2 ^ S) (hreg : 5 ^ R * 2 ^ S ≤ 16 ^ R) :
    1 ≤ R ∧ 1 ≤ S := by
  refine ⟨?_, lg_one_le_S hlt⟩
  rcases Nat.eq_zero_or_pos R with h | h
  · subst h
    rw [pow_zero] at hlt
    rw [pow_zero, pow_zero, one_mul] at hreg
    omega
  · exact h

theorem lg_not_two_dvd {R S : ℕ} (hS : 1 ≤ S) (hlt : 3 ^ R < 2 ^ S) : ¬ 2 ∣ 2 ^ S - 3 ^ R := by
  intro h
  have h1 : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
  have h2 : 2 ∣ 2 ^ S - (2 ^ S - 3 ^ R) := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self hlt.le] at h2
  have h3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  norm_num at h3

theorem lg_not_three_dvd {R S : ℕ} (hR : 1 ≤ R) (hlt : 3 ^ R < 2 ^ S) :
    ¬ 3 ∣ 2 ^ S - 3 ^ R := by
  intro h
  have h1 : 3 ∣ 3 ^ R := dvd_pow_self 3 (by omega)
  have h2 : 3 ∣ 2 ^ S - 3 ^ R + 3 ^ R := dvd_add h h1
  rw [Nat.sub_add_cancel hlt.le] at h2
  have h3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
  norm_num at h3

/-- D 的素因子都 ≥ 5。 -/
theorem lg_five_le {R S p : ℕ} (hR : 1 ≤ R) (hlt : 3 ^ R < 2 ^ S) (hp : p.Prime)
    (hpD : p ∣ 2 ^ S - 3 ^ R) : 5 ≤ p := by
  have hS := lg_one_le_S hlt
  by_contra h
  push Not at h
  have h2 := hp.two_le
  interval_cases p
  · exact lg_not_two_dvd hS hlt hpD
  · exact lg_not_three_dvd hR hlt hpD
  · norm_num at hp

theorem lg_coprime_of_dvd {R S M : ℕ} (hR : 1 ≤ R) (hlt : 3 ^ R < 2 ^ S)
    (hM : M ∣ 2 ^ S - 3 ^ R) : Nat.Coprime 2 M ∧ Nat.Coprime 3 M := by
  have hS := lg_one_le_S hlt
  exact ⟨Nat.Coprime.coprime_dvd_right hM
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (lg_not_two_dvd hS hlt)),
    Nat.Coprime.coprime_dvd_right hM
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (lg_not_three_dvd hR hlt))⟩

/-! ## 1. 外部假设：Evertse–Győry 型 p 进界 -/

/-- **Evertse–Győry 型 p 进界（假设）**：∃ C > 0，对 5 ≤ p 与 G4 区域中的 (R, S)，
v_p(2^S − 3^R)·ln p ≤ C·(p / ln p)·ln(pR)。 -/
def EvertseGyory : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R S p : ℕ, 5 ≤ p → p.Prime → 3 ^ R < 2 ^ S → 5 ^ R * 2 ^ S ≤ 16 ^ R →
    ((2 ^ S - 3 ^ R).factorization p : ℝ) * Real.log p ≤
      C * p / Real.log p * Real.log (p * R)

/-! ## 2. 素数和 Σ_{p ≤ P} p / ln p ≪ P² / ln²P -/

/-- Σ_{p ≤ P} ln p = ln(P#) ≤ P·ln 4。 -/
theorem sum_log_primes_le (P : ℕ) :
    ∑ p ∈ (range (P + 1)).filter (fun p => p.Prime), Real.log p ≤ P * Real.log 4 := by
  have h1 : ∑ p ∈ (range (P + 1)).filter (fun p => p.Prime), Real.log p =
      Real.log (primorial P) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [h1, ← Real.log_pow]
  have h2 : (primorial P : ℝ) ≤ (4 : ℝ) ^ P := by exact_mod_cast primorial_le_four_pow P
  have h3 : (0 : ℝ) < primorial P := by exact_mod_cast primorial_pos P
  exact Real.log_le_log h3 h2

/-- **素数和**：Σ_{p ≤ P} p / ln p ≤ 16·P² / ln²P（P ≥ 2）。
p² ≤ P 的素数贡献 ≤ 2P ≤ 8P²/ln²P；p² > P 的素数满足 ln p > (ln P)/2，
贡献 ≤ (4P/ln²P)·Σ ln p ≤ (4P/ln²P)·P ln 4 ≤ 8P²/ln²P。 -/
theorem sum_prime_div_log_le (P : ℕ) (hP : 2 ≤ P) :
    ∑ p ∈ (range (P + 1)).filter (fun p => p.Prime), (p : ℝ) / Real.log p ≤
      16 * (P : ℝ) ^ 2 / Real.log P ^ 2 := by
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlP2 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP2
  have hL0 : 0 < Real.log P := by linarith
  have hL2 : 0 < Real.log P ^ 2 := pow_pos hL0 2
  -- ln²P ≤ 4P
  have hLsq : Real.log P ^ 2 ≤ 4 * P := by
    have h1 : Real.log (Real.sqrt P) = Real.log P / 2 := Real.log_sqrt (by linarith)
    have h2 : Real.log (Real.sqrt P) ≤ Real.sqrt P - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
    have h3 : Real.sqrt P ^ 2 = P := Real.sq_sqrt (by linarith)
    have h4 : Real.log P ≤ 2 * Real.sqrt P := by linarith
    have h5 := pow_le_pow_left₀ hL0.le h4 2
    nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not ((range (P + 1)).filter (fun p => p.Prime))
    (fun p => p * p ≤ P)]
  -- 小素数：p² ≤ P
  have hsmall : ∑ p ∈ ((range (P + 1)).filter (fun p => p.Prime)).filter (fun p => p * p ≤ P),
      (p : ℝ) / Real.log p ≤ 2 * P := by
    have hk : Nat.sqrt P * Nat.sqrt P ≤ P := Nat.sqrt_le P
    have hterm : ∀ p ∈ ((range (P + 1)).filter (fun p => p.Prime)).filter (fun p => p * p ≤ P),
        (p : ℝ) / Real.log p ≤ 2 * (Nat.sqrt P : ℝ) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      have hpr : p.Prime := hp.1.2
      have hpk : p ≤ Nat.sqrt P := Nat.le_sqrt.mpr hp.2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
      have hlp0 : 0 < Real.log p := by linarith
      have hpk' : (p : ℝ) ≤ Nat.sqrt P := by exact_mod_cast hpk
      rw [div_le_iff₀ hlp0]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.sqrt P))
        (by linarith : (0 : ℝ) ≤ Real.log p - 1 / 2)]
    have hcard : (((range (P + 1)).filter (fun p => p.Prime)).filter
        (fun p => p * p ≤ P)).card ≤ Nat.sqrt P := by
      calc _ ≤ (Finset.Icc 1 (Nat.sqrt P)).card := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_filter, Finset.mem_filter] at hp
            rw [Finset.mem_Icc]
            exact ⟨hp.1.2.one_lt.le, Nat.le_sqrt.mpr hp.2⟩
        _ = Nat.sqrt P := by simp
    have hk' : ((Nat.sqrt P : ℕ) : ℝ) * (Nat.sqrt P : ℕ) ≤ P := by exact_mod_cast hk
    calc _ ≤ (((range (P + 1)).filter (fun p => p.Prime)).filter (fun p => p * p ≤ P)).card •
            (2 * (Nat.sqrt P : ℝ)) := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((((range (P + 1)).filter (fun p => p.Prime)).filter
            (fun p => p * p ≤ P)).card : ℝ) * (2 * (Nat.sqrt P : ℝ)) := nsmul_eq_mul _ _
      _ ≤ (Nat.sqrt P : ℝ) * (2 * (Nat.sqrt P : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      _ ≤ 2 * P := by linarith
  -- 大素数：p² > P
  have hlarge : ∑ p ∈ ((range (P + 1)).filter (fun p => p.Prime)).filter
      (fun p => ¬ p * p ≤ P), (p : ℝ) / Real.log p ≤ 8 * (P : ℝ) ^ 2 / Real.log P ^ 2 := by
    have hterm : ∀ p ∈ ((range (P + 1)).filter (fun p => p.Prime)).filter
        (fun p => ¬ p * p ≤ P),
        (p : ℝ) / Real.log p ≤ (4 * P / Real.log P ^ 2) * Real.log p := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨⟨hpP, hpr⟩, hpp⟩ := hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hpP' : (p : ℝ) ≤ P := by exact_mod_cast Nat.lt_succ_iff.mp hpP
      have hlp0 : 0 < Real.log p := Real.log_pos (by linarith)
      have hsq : (P : ℝ) < (p : ℝ) ^ 2 := by
        have h1 : P < p * p := not_le.mp hpp
        have h2 : (P : ℝ) < ((p * p : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        nlinarith
      have hlog : Real.log P < 2 * Real.log p := by
        have e : Real.log ((p : ℝ) ^ 2) = 2 * Real.log p := by rw [Real.log_pow]; norm_num
        rw [← e]
        exact Real.log_lt_log (by linarith) hsq
      rw [div_le_iff₀ hlp0, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hL2]
      have e1 : Real.log P ^ 2 ≤ 4 * Real.log p ^ 2 := by nlinarith
      have e2 : (p : ℝ) * Real.log P ^ 2 ≤ p * (4 * Real.log p ^ 2) :=
        mul_le_mul_of_nonneg_left e1 (by linarith)
      have e3 : (p : ℝ) * (4 * Real.log p ^ 2) ≤ P * (4 * Real.log p ^ 2) :=
        mul_le_mul_of_nonneg_right hpP' (by positivity)
      nlinarith [e2, e3]
    have hl4 : Real.log 4 ≤ 2 := by
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      rw [e]; linarith
    have hc0 : 0 ≤ 4 * (P : ℝ) / Real.log P ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hL2.le
    calc _ ≤ ∑ p ∈ ((range (P + 1)).filter (fun p => p.Prime)).filter (fun p => ¬ p * p ≤ P),
            (4 * P / Real.log P ^ 2) * Real.log p := Finset.sum_le_sum hterm
      _ = (4 * P / Real.log P ^ 2) * ∑ p ∈ ((range (P + 1)).filter (fun p => p.Prime)).filter
            (fun p => ¬ p * p ≤ P), Real.log p := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * P / Real.log P ^ 2) * (P * Real.log 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          calc _ ≤ ∑ p ∈ (range (P + 1)).filter (fun p => p.Prime), Real.log p :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun p _ _ => Real.log_natCast_nonneg p)
            _ ≤ _ := sum_log_primes_le P
      _ ≤ (4 * P / Real.log P ^ 2) * (P * 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hl4 (Nat.cast_nonneg _)) hc0
      _ = 8 * (P : ℝ) ^ 2 / Real.log P ^ 2 := by ring
  have hsmall' : (2 * P : ℝ) ≤ 8 * (P : ℝ) ^ 2 / Real.log P ^ 2 := by
    rw [le_div_iff₀ hL2]
    nlinarith [Nat.cast_nonneg (α := ℝ) P]
  calc _ ≤ 8 * (P : ℝ) ^ 2 / Real.log P ^ 2 + 8 * (P : ℝ) ^ 2 / Real.log P ^ 2 :=
        add_le_add (hsmall.trans hsmall') hlarge
    _ = 16 * (P : ℝ) ^ 2 / Real.log P ^ 2 := by ring

/-! ## 3. 小质数部分 E_small = o(R)（以 `EvertseGyory` 为假设） -/

/-- **显式界**：Evertse–Győry 型界 ⇒ E_small(P, D) ≤ C·ln(PR)·16P²/ln²P（P ≥ 2）。 -/
theorem excessSmall_le_of_EG {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ R S p : ℕ, 5 ≤ p → p.Prime → 3 ^ R < 2 ^ S → 5 ^ R * 2 ^ S ≤ 16 ^ R →
      ((2 ^ S - 3 ^ R).factorization p : ℝ) * Real.log p ≤
        C * p / Real.log p * Real.log (p * R))
    {R S P : ℕ} (hlt : 3 ^ R < 2 ^ S) (hreg : 5 ^ R * 2 ^ S ≤ 16 ^ R) (hP : 2 ≤ P) :
    excessSmall P (2 ^ S - 3 ^ R) ≤
      C * Real.log (P * R) * (16 * (P : ℝ) ^ 2 / Real.log P ^ 2) := by
  obtain ⟨hR1, _⟩ := lg_region_pos hlt hreg
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hPr : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hlogPR : 0 ≤ Real.log (P * R) := Real.log_nonneg (by nlinarith)
  have hK0 : 0 ≤ C * Real.log (P * R) := mul_nonneg hC0.le hlogPR
  unfold excessSmall
  calc ∑ p ∈ (2 ^ S - 3 ^ R : ℕ).primeFactors.filter (fun p => p ≤ P),
        (((2 ^ S - 3 ^ R).factorization p : ℝ) - 1) * Real.log p
      ≤ ∑ p ∈ (2 ^ S - 3 ^ R : ℕ).primeFactors.filter (fun p => p ≤ P),
          C * Real.log (P * R) * ((p : ℝ) / Real.log p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_filter] at hp
        obtain ⟨hpD, hpP⟩ := hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpD
        have hp5 : 5 ≤ p := lg_five_le hR1 hlt hpr (Nat.dvd_of_mem_primeFactors hpD)
        have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        have hpPr : (p : ℝ) ≤ P := by exact_mod_cast hpP
        have hlp : 0 < Real.log p := Real.log_pos (by linarith)
        have hv := hC R S p hp5 hpr hlt hreg
        have hlog1 : Real.log (p * R) ≤ Real.log (P * R) :=
          Real.log_le_log (by nlinarith) (by nlinarith)
        have hcp : 0 ≤ C * p / Real.log p := div_nonneg (by nlinarith) hlp.le
        calc (((2 ^ S - 3 ^ R).factorization p : ℝ) - 1) * Real.log p
            ≤ ((2 ^ S - 3 ^ R).factorization p : ℝ) * Real.log p := by nlinarith
          _ ≤ C * p / Real.log p * Real.log (p * R) := hv
          _ ≤ C * p / Real.log p * Real.log (P * R) := mul_le_mul_of_nonneg_left hlog1 hcp
          _ = C * Real.log (P * R) * ((p : ℝ) / Real.log p) := by ring
    _ ≤ ∑ p ∈ (range (P + 1)).filter (fun p => p.Prime),
          C * Real.log (P * R) * ((p : ℝ) / Real.log p) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, Nat.prime_of_mem_primeFactors hp.1⟩
        · intro p _ _
          exact mul_nonneg hK0 (div_nonneg (Nat.cast_nonneg p) (Real.log_natCast_nonneg p))
    _ = C * Real.log (P * R) * ∑ p ∈ (range (P + 1)).filter (fun p => p.Prime),
          (p : ℝ) / Real.log p := (Finset.mul_sum _ _ _).symm
    _ ≤ C * Real.log (P * R) * (16 * (P : ℝ) ^ 2 / Real.log P ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_prime_div_log_le P hP) hK0

/-- **G4.A（√R 截断）**：在 `EvertseGyory` 下，取 P = ⌊√R·(ln R)^{1/2−η}⌋（0 < η ≤ 1/2），
对 G4 区域一致地有 E_small(P, 2^S − 3^R) = o(R)。
证明：记 L = ln R，A = L^{1/2−η}，B = L^{2η}，则 A²B = L，P² ≤ RA²，ln P ≥ L/4，ln(PR) ≤ 2L，
于是 E_small ≤ C·2L·16RA²·16/L² = 512·C·R/B，而 B → ∞。 -/
theorem excessSmall_sqrt_of_EG (hEG : EvertseGyory) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R S : ℕ, R₀ ≤ R → 3 ^ R < 2 ^ S →
      5 ^ R * 2 ^ S ≤ 16 ^ R →
      excessSmall ⌊Real.sqrt R * Real.log R ^ (1 / 2 - η)⌋₊ (2 ^ S - 3 ^ R) ≤ ε * R := by
  obtain ⟨C, hC0, hC⟩ := hEG
  intro ε hε
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 512 * C / ε := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; exact div_pos (by linarith) hε
  have hεX : ε * X = 512 * C := by rw [hX, mul_comm]; exact div_mul_cancel₀ _ hε.ne'
  refine ⟨⌈Real.exp (X ^ (2 * η)⁻¹)⌉₊ + 16, fun R S hR hlt hreg => ?_⟩
  have hR16n : 16 ≤ R := by omega
  have hR16 : (16 : ℝ) ≤ R := by exact_mod_cast hR16n
  have hRpos : (0 : ℝ) < R := by linarith
  -- L = ln R
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hL16 : Real.log 16 ≤ Real.log R := Real.log_le_log (by norm_num) hR16
  have hL1 : 1 ≤ Real.log R := by linarith
  have hL0 : 0 < Real.log R := by linarith
  have hLR : Real.log R ≤ R := by have := Real.log_le_sub_one_of_pos hRpos; linarith
  -- B = L^{2η} ≥ X
  have hexp : Real.exp (X ^ (2 * η)⁻¹) ≤ R := by
    have h1 := Nat.le_ceil (Real.exp (X ^ (2 * η)⁻¹))
    have h2 : ((⌈Real.exp (X ^ (2 * η)⁻¹)⌉₊ + 16 : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
    push_cast at h2
    linarith
  have hLX : X ^ (2 * η)⁻¹ ≤ Real.log R := (Real.le_log_iff_exp_le hRpos).mpr hexp
  have h2η : 0 < 2 * η := by linarith
  have hBX : X ≤ Real.log R ^ (2 * η) := by
    calc X = (X ^ (2 * η)⁻¹) ^ (2 * η) := (Real.rpow_inv_rpow hX0.le h2η.ne').symm
      _ ≤ Real.log R ^ (2 * η) := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hLX h2η.le
  have hB1 : 1 ≤ Real.log R ^ (2 * η) := Real.one_le_rpow hL1 h2η.le
  -- A = L^{1/2−η}，A²·B = L
  have hA1 : 1 ≤ Real.log R ^ (1 / 2 - η) := Real.one_le_rpow hL1 (by linarith)
  have hAB : (Real.log R ^ (1 / 2 - η)) ^ 2 * Real.log R ^ (2 * η) = Real.log R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0,
      show (1 / 2 - η) * ((2 : ℕ) : ℝ) + 2 * η = 1 by push_cast; ring, Real.rpow_one]
  have hA2L : (Real.log R ^ (1 / 2 - η)) ^ 2 ≤ Real.log R := by
    have h := mul_le_mul_of_nonneg_left hB1 (sq_nonneg (Real.log R ^ (1 / 2 - η)))
    rw [mul_one, hAB] at h
    exact h
  -- P 的大小
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌊Real.sqrt R * Real.log R ^ (1 / 2 - η)⌋₊ := ⟨_, rfl⟩
  rw [← hP]
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt R := by
    have e : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← e]
    exact Real.sqrt_le_sqrt hR16
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hRpos.le
  have hs0 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
  have hprod0 : 0 ≤ Real.sqrt R * Real.log R ^ (1 / 2 - η) := mul_nonneg hs0 (by linarith)
  have hPup : (P : ℝ) ≤ Real.sqrt R * Real.log R ^ (1 / 2 - η) := by
    rw [hP]; exact Nat.floor_le hprod0
  have hPlo : Real.sqrt R / 2 ≤ (P : ℝ) := by
    have h1 : Real.sqrt R * Real.log R ^ (1 / 2 - η) < P + 1 := by
      rw [hP]; exact Nat.lt_floor_add_one _
    have h2 : Real.sqrt R ≤ Real.sqrt R * Real.log R ^ (1 / 2 - η) := by nlinarith
    linarith
  have hP2 : 2 ≤ P := by
    have h : (2 : ℝ) ≤ P := by linarith
    exact_mod_cast h
  have hPpos : (0 : ℝ) < P := by linarith
  have hP2up : (P : ℝ) ^ 2 ≤ R * (Real.log R ^ (1 / 2 - η)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg P) hPup 2
    rw [mul_pow, hsq] at h1
    exact h1
  have hPR : (P : ℝ) ≤ R := by
    have h1 : (P : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
      calc (P : ℝ) ^ 2 ≤ R * (Real.log R ^ (1 / 2 - η)) ^ 2 := hP2up
        _ ≤ R * Real.log R := mul_le_mul_of_nonneg_left hA2L hRpos.le
        _ ≤ R * R := mul_le_mul_of_nonneg_left hLR hRpos.le
        _ = (R : ℝ) ^ 2 := by ring
    nlinarith
  have hlogP : Real.log R / 4 ≤ Real.log P := by
    have h1 : Real.log (Real.sqrt R / 2) ≤ Real.log P := Real.log_le_log (by linarith) hPlo
    have h2 : Real.log (Real.sqrt R / 2) = Real.log R / 2 - Real.log 2 := by
      rw [Real.log_div (by linarith : (0 : ℝ) < Real.sqrt R).ne' (by norm_num),
        Real.log_sqrt hRpos.le]
    linarith
  have hlP0 : 0 < Real.log P := by linarith
  have hlogPR : Real.log (P * R) ≤ 2 * Real.log R := by
    have h1 : Real.log (P * R) ≤ Real.log (R * R) :=
      Real.log_le_log (mul_pos hPpos hRpos) (by nlinarith)
    rw [Real.log_mul hRpos.ne' hRpos.ne'] at h1
    linarith
  -- 合并
  refine (excessSmall_le_of_EG hC0 hC hlt hreg hP2).trans ?_
  rw [show C * Real.log (P * R) * (16 * (P : ℝ) ^ 2 / Real.log P ^ 2) =
      C * Real.log (P * R) * (16 * (P : ℝ) ^ 2) / Real.log P ^ 2 by ring,
    div_le_iff₀ (pow_pos hlP0 2)]
  have k1 : C * Real.log (P * R) * (16 * (P : ℝ) ^ 2) ≤
      C * (2 * Real.log R) * (16 * (R * (Real.log R ^ (1 / 2 - η)) ^ 2)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlogPR hC0.le) (by linarith) (by positivity)
      (mul_nonneg hC0.le (by linarith))
  have k2 : 512 * C * (Real.log R ^ (1 / 2 - η)) ^ 2 ≤ ε * Real.log R := by
    have h : 512 * C ≤ ε * Real.log R ^ (2 * η) := by
      rw [← hεX]; exact mul_le_mul_of_nonneg_left hBX hε.le
    calc 512 * C * (Real.log R ^ (1 / 2 - η)) ^ 2
        ≤ ε * Real.log R ^ (2 * η) * (Real.log R ^ (1 / 2 - η)) ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = ε * ((Real.log R ^ (1 / 2 - η)) ^ 2 * Real.log R ^ (2 * η)) := by ring
      _ = ε * Real.log R := by rw [hAB]
  have k3 : Real.log R ^ 2 / 16 ≤ Real.log P ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith) hlogP 2
    have e : (Real.log R / 4) ^ 2 = Real.log R ^ 2 / 16 := by ring
    linarith
  have k2' : R * Real.log R * (512 * C * (Real.log R ^ (1 / 2 - η)) ^ 2) ≤
      R * Real.log R * (ε * Real.log R) :=
    mul_le_mul_of_nonneg_left k2 (mul_nonneg hRpos.le hL0.le)
  have k3' : ε * R * (Real.log R ^ 2 / 16) ≤ ε * R * Real.log P ^ 2 :=
    mul_le_mul_of_nonneg_left k3 (mul_nonneg hε.le hRpos.le)
  nlinarith [k1, k2', k3']

/-! ## 4. divisor packing：q_L·rad(q_L) ∣ D，ln q_L = E_large -/

/-- p > P 且 p² ∣ D（即 v_p(D) ≥ 2）的素数 p。 -/
def bigSqSet (P D : ℕ) : Finset ℕ :=
  (D.primeFactors.filter (fun p => ¬ p ≤ P)).filter (fun p => 2 ≤ D.factorization p)

/-- q_L = ∏_{p > P, p² ∣ D} p^{v_p(D) − 1}。 -/
def qL (P D : ℕ) : ℕ := ∏ p ∈ bigSqSet P D, p ^ (D.factorization p - 1)

/-- 打包模数 M = q_L·rad(q_L)。 -/
noncomputable def packM (P D : ℕ) : ℕ := qL P D * UniqueFactorizationMonoid.radical (qL P D)

theorem mem_bigSqSet {P D p : ℕ} :
    p ∈ bigSqSet P D ↔ (p ∈ D.primeFactors ∧ ¬ p ≤ P) ∧ 2 ≤ D.factorization p := by
  rw [bigSqSet, Finset.mem_filter, Finset.mem_filter]

theorem prime_of_mem_bigSqSet {P D p : ℕ} (hp : p ∈ bigSqSet P D) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_bigSqSet.mp hp).1.1

theorem qL_pos (P D : ℕ) : 0 < qL P D :=
  Finset.prod_pos fun p hp => pow_pos (prime_of_mem_bigSqSet hp).pos _

theorem primeFactors_qL (P D : ℕ) : (qL P D).primeFactors = bigSqSet P D := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hqd, _⟩
    rw [qL] at hqd
    obtain ⟨p, hp, hqp⟩ := (Nat.Prime.prime hq).exists_mem_finset_dvd hqd
    have hpq : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq (prime_of_mem_bigSqSet hp)).mp (hq.dvd_of_dvd_pow hqp)
    rw [hpq]
    exact hp
  · intro hq
    refine ⟨prime_of_mem_bigSqSet hq, ?_, (qL_pos P D).ne'⟩
    have h2 := (mem_bigSqSet.mp hq).2
    rw [qL]
    exact (dvd_pow_self q (by omega)).trans
      (Finset.dvd_prod_of_mem (fun p => p ^ (D.factorization p - 1)) hq)

/-- rad(q_L) = ∏_{p > P, p² ∣ D} p。 -/
theorem radical_qL (P D : ℕ) :
    (UniqueFactorizationMonoid.radical (qL P D) : ℕ) = ∏ p ∈ bigSqSet P D, p := by
  rw [Nat.radical_eq_prod_primeFactors, primeFactors_qL]

/-- **divisor packing**：q_L·rad(q_L) = ∏_{p > P, p² ∣ D} p^{v_p(D)} ∣ D。 -/
theorem packM_dvd (P D : ℕ) : packM P D ∣ D := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · rw [hD]; exact dvd_zero _
  have e1 : packM P D = ∏ p ∈ bigSqSet P D, p ^ D.factorization p := by
    rw [packM, radical_qL, qL, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h2 := (mem_bigSqSet.mp hp).2
    exact pow_sub_one_mul (by omega) p
  rw [e1]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hD.ne']
  exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => (mem_bigSqSet.mp hp).1.1

/-- **ln q_L = E_large(P, D)**（v_p(D) = 1 的项贡献为 0）。 -/
theorem log_qL (P D : ℕ) : Real.log (qL P D) = excessLarge P D := by
  have hcast : ((qL P D : ℕ) : ℝ) = ∏ p ∈ bigSqSet P D, ((p : ℝ) ^ (D.factorization p - 1)) := by
    simp [qL, Nat.cast_prod, Nat.cast_pow]
  have hterm : ∀ p ∈ bigSqSet P D, Real.log ((p : ℝ) ^ (D.factorization p - 1)) =
      ((D.factorization p : ℝ) - 1) * Real.log p := by
    intro p hp
    have h2 := (mem_bigSqSet.mp hp).2
    rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ D.factorization p), Nat.cast_one]
  have hfilt : ∑ p ∈ bigSqSet P D, ((D.factorization p : ℝ) - 1) * Real.log p =
      excessLarge P D := by
    unfold excessLarge bigSqSet
    refine Finset.sum_filter_of_ne fun p hp hne => ?_
    by_contra h2
    apply hne
    rw [Finset.mem_filter] at hp
    have h0 : D.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp.1
    have h1 : D.factorization p = 1 := by omega
    rw [h1, Nat.cast_one, sub_self, zero_mul]
  rw [hcast, Real.log_prod, Finset.sum_congr rfl hterm, hfilt]
  intro p hp
  exact pow_ne_zero _ (by exact_mod_cast (prime_of_mem_bigSqSet hp).ne_zero)

/-- E_large(P, D) ≤ ln(q_L·rad q_L)。 -/
theorem excessLarge_le_log_packM (P D : ℕ) : excessLarge P D ≤ Real.log (packM P D) := by
  rw [← log_qL, packM, Nat.cast_mul]
  have h1 : (0 : ℝ) < qL P D := by exact_mod_cast qL_pos P D
  have hr : 0 < ∏ p ∈ bigSqSet P D, p :=
    Finset.prod_pos fun p hp => (prime_of_mem_bigSqSet hp).pos
  have h2 : (1 : ℝ) ≤ (UniqueFactorizationMonoid.radical (qL P D) : ℕ) := by
    rw [radical_qL]; exact_mod_cast hr
  rw [Real.log_mul h1.ne' (by linarith)]
  have := Real.log_nonneg h2
  linarith

/-! ## 5. 二维格引理 -/

/-- 叉积 u × v = u₁v₂ − u₂v₁。 -/
def cross (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- 欧氏范数的平方 |v|² = v₁² + v₂²。 -/
def sqn (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

theorem cross_add (u v w : ℤ × ℤ) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, Prod.fst_add, Prod.snd_add]; ring

theorem cross_sub (u v w : ℤ × ℤ) : cross u (v - w) = cross u v - cross u w := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem cross_neg (u v : ℤ × ℤ) : cross u (-v) = -cross u v := by
  simp only [cross, Prod.fst_neg, Prod.snd_neg]; ring

theorem cross_smul (u v : ℤ × ℤ) (k : ℤ) : cross u (k • v) = k * cross u v := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem smul_cross (u v : ℤ × ℤ) (k : ℤ) : cross (k • u) v = k * cross u v := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem cross_self (u : ℤ × ℤ) : cross u u = 0 := by
  simp only [cross]; ring

theorem coset_diff (a b a' b' : ℤ) (u e : ℤ × ℤ) :
    -(a • u + b • e) + (a' • u + b' • e) = (a' - a) • u + (b' - b) • e := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

/-- **鸽笼**：设 Λ 的指数 N 有限、u₀ × e = 1，并且 |t| < d、t·u₀ ∈ Λ ⇒ t = 0。
则存在 w ∈ Λ，0 < u₀ × w 且 d·(u₀ × w) ≤ N。
（取 [0, d) × [0, ⌊N/d⌋] 中的点 t·u₀ + j·e，共 d(⌊N/d⌋ + 1) > N 个，必有两个落在同一陪集。） -/
theorem exists_small_cross (Λ : AddSubgroup (ℤ × ℤ)) (hN : Λ.index ≠ 0) {u₀ e : ℤ × ℤ}
    (he : cross u₀ e = 1) {d : ℕ} (hd : 0 < d)
    (hmin : ∀ t : ℤ, t • u₀ ∈ Λ → -(d : ℤ) < t → t < d → t = 0) :
    ∃ w ∈ Λ, 0 < cross u₀ w ∧ (d : ℤ) * cross u₀ w ≤ Λ.index := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Λ.index / d := ⟨_, rfl⟩
  have hdq : d * q ≤ Λ.index := by rw [hq]; exact Nat.mul_div_le _ _
  have hlt : Λ.index < d * (q + 1) := by rw [hq]; exact Nat.lt_mul_div_succ _ hd
  have hdq' : (d : ℤ) * (q : ℤ) ≤ (Λ.index : ℤ) := by exact_mod_cast hdq
  by_contra H
  push Not at H
  let f : Fin d × Fin (q + 1) → (ℤ × ℤ) ⧸ Λ := fun x =>
    QuotientAddGroup.mk ((((x.1 : ℕ) : ℤ)) • u₀ + (((x.2 : ℕ) : ℤ)) • e)
  have hf : Function.Injective f := by
    rintro ⟨t, j⟩ ⟨t', j'⟩ hfx
    have hmem : -((((t : ℕ) : ℤ)) • u₀ + (((j : ℕ) : ℤ)) • e) +
        ((((t' : ℕ) : ℤ)) • u₀ + (((j' : ℕ) : ℤ)) • e) ∈ Λ := QuotientAddGroup.eq.mp hfx
    rw [coset_diff] at hmem
    have hc : cross u₀ ((((t' : ℕ) : ℤ) - ((t : ℕ) : ℤ)) • u₀ +
        (((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ)) • e) = ((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by
      rw [cross_add, cross_smul, cross_smul, cross_self, he]; ring
    have ht := t.isLt
    have ht' := t'.isLt
    have hj := j.isLt
    have hj' := j'.isLt
    rcases lt_trichotomy ((j : ℕ) : ℤ) ((j' : ℕ) : ℤ) with hjj | hjj | hjj
    · exfalso
      have h1 := H _ hmem (by rw [hc]; linarith)
      rw [hc] at h1
      have h2 : ((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≤ q := by omega
      have h3 : (d : ℤ) * (((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ≤ (d : ℤ) * q :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hjeq : (j : ℕ) = (j' : ℕ) := by exact_mod_cast hjj
      rw [hjj, sub_self, zero_smul, add_zero] at hmem
      have h0 := hmin _ hmem (by omega) (by omega)
      -- 先在 t、t' 上用 omega；直接对 Prod.ext 的目标用 omega 时，目标里是未化简的
      -- `(t, j).1`，omega 把它当成和 t 无关的原子。
      have ht0 : (t : ℕ) = (t' : ℕ) := by omega
      exact Prod.ext (Fin.ext ht0) (Fin.ext hjeq)
    · exfalso
      have hmem' := Λ.neg_mem hmem
      have hc' : cross u₀ (-((((t' : ℕ) : ℤ) - ((t : ℕ) : ℤ)) • u₀ +
          (((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ)) • e)) = ((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ) := by
        rw [cross_neg, hc]; ring
      have h1 := H _ hmem' (by rw [hc']; linarith)
      rw [hc'] at h1
      have h2 : ((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ) ≤ q := by omega
      have h3 : (d : ℤ) * (((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ)) ≤ (d : ℤ) * q :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
  have hcard := Finite.card_le_of_injective' hf (fun h0 => absurd h0 hN)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hidx : Nat.card ((ℤ × ℤ) ⧸ Λ) = Λ.index := rfl
  rw [hidx] at hcard
  exact absurd hlt (not_lt.mpr hcard)

/-- **格基引理**：Λ ⊆ ℤ² 的指数 N 有限，u₀ 本原（gcd = 1），d 是使 d·u₀ ∈ Λ 的最小正整数，
u = d·u₀。则存在 w ∈ Λ，使 {u, w} 是 Λ 的基，0 < u × w ≤ N，且 4|u|²|w|² ≤ |u|⁴ + 4N²
（即 |w| ≤ |u|/2 + N/|u|）。 -/
theorem lattice_basis (Λ : AddSubgroup (ℤ × ℤ)) (hN : Λ.index ≠ 0) {u₀ : ℤ × ℤ}
    (hu₀ : Int.gcd u₀.1 u₀.2 = 1) {d : ℕ} (hd : 0 < d) (hdu : (d : ℤ) • u₀ ∈ Λ)
    (hmin : ∀ t : ℕ, 0 < t → t < d → (t : ℤ) • u₀ ∉ Λ) :
    ∃ w ∈ Λ, 0 < cross ((d : ℤ) • u₀) w ∧ cross ((d : ℤ) • u₀) w ≤ Λ.index ∧
      (∀ v ∈ Λ, ∃ a b : ℤ, v = a • ((d : ℤ) • u₀) + b • w) ∧
      4 * sqn ((d : ℤ) • u₀) * sqn w ≤ sqn ((d : ℤ) • u₀) ^ 2 + 4 * (Λ.index : ℤ) ^ 2 := by
  classical
  -- Bézout：u₀.1·α + u₀.2·β = 1
  obtain ⟨α, β, hαβ⟩ : ∃ α β : ℤ, u₀.1 * α + u₀.2 * β = 1 := by
    refine ⟨Int.gcdA u₀.1 u₀.2, Int.gcdB u₀.1 u₀.2, ?_⟩
    have h := Int.gcd_eq_gcd_ab u₀.1 u₀.2
    rw [hu₀, Nat.cast_one] at h
    exact h.symm
  have he : cross u₀ (-β, α) = 1 := by
    simp only [cross]; linear_combination hαβ
  have hmin' : ∀ t : ℤ, t • u₀ ∈ Λ → -(d : ℤ) < t → t < d → t = 0 := by
    intro t ht h1 h2
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · refine hmin (-t).toNat (by omega) (by omega) ?_
      have e : (((-t).toNat : ℕ) : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      rw [e, neg_smul]
      exact Λ.neg_mem ht
    · refine hmin t.toNat (by omega) (by omega) ?_
      rw [Int.toNat_of_nonneg hpos.le]
      exact ht
  obtain ⟨w₁, hw₁, hc₁, hd₁⟩ := exists_small_cross Λ hN he hd hmin'
  -- u₀ × w 的最小正值 m
  have hex : ∃ k : ℕ, 0 < k ∧ ∃ w ∈ Λ, cross u₀ w = k :=
    ⟨(cross u₀ w₁).toNat, by omega, w₁, hw₁, by omega⟩
  obtain ⟨hm0, w₂, hw₂, hcw₂⟩ := Nat.find_spec hex
  have hm1 : Nat.find hex ≤ (cross u₀ w₁).toNat :=
    Nat.find_min' hex ⟨by omega, w₁, hw₁, by omega⟩
  have hmmin : ∀ k : ℕ, k < Nat.find hex → ¬ (0 < k ∧ ∃ w ∈ Λ, cross u₀ w = k) :=
    fun k hk => Nat.find_min hex hk
  generalize Nat.find hex = m at hm0 hcw₂ hm1 hmmin
  have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
  have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
  -- {u, w₂} 是基
  have hbasis₂ : ∀ v ∈ Λ, ∃ a b : ℤ, v = a • ((d : ℤ) • u₀) + b • w₂ := by
    intro v hv
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k = cross u₀ v / m := ⟨_, rfl⟩
    have hz : v - k • w₂ ∈ Λ := Λ.sub_mem hv (Λ.zsmul_mem hw₂ k)
    have hcz : cross u₀ (v - k • w₂) = cross u₀ v % m := by
      rw [cross_sub, cross_smul, hcw₂, Int.emod_def, hk]; ring
    have hcz0 : cross u₀ (v - k • w₂) = 0 := by
      have h1 : 0 ≤ cross u₀ v % m := Int.emod_nonneg _ hm0'.ne'
      have h2 : cross u₀ v % m < m := Int.emod_lt_of_pos _ hm0'
      by_contra hne
      have hpos : 0 < cross u₀ (v - k • w₂) := by
        rw [hcz]
        exact lt_of_le_of_ne h1 (by rw [← hcz]; exact Ne.symm hne)
      have h3 : cross u₀ (v - k • w₂) < m := by rw [hcz]; exact h2
      exact hmmin (cross u₀ (v - k • w₂)).toNat (by omega)
        ⟨by omega, v - k • w₂, hz, by omega⟩
    -- u₀ × z = 0 ⇒ z = T·u₀，T = α z₁ + β z₂
    obtain ⟨T, hT⟩ : ∃ T : ℤ, T = α * (v - k • w₂).1 + β * (v - k • w₂).2 := ⟨_, rfl⟩
    have hc0 : u₀.1 * (v - k • w₂).2 - u₀.2 * (v - k • w₂).1 = 0 := hcz0
    have hzT : v - k • w₂ = T • u₀ := by
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        rw [hT]
        linear_combination (-(v - k • w₂).1) * hαβ + (-β) * hc0
      · simp only [Prod.smul_snd, smul_eq_mul]
        rw [hT]
        linear_combination (-(v - k • w₂).2) * hαβ + α * hc0
    have hTmem : T • u₀ ∈ Λ := hzT ▸ hz
    -- d ∣ T
    have hr0 : T % d = 0 := by
      have hmem : (T % (d : ℤ)) • u₀ ∈ Λ := by
        have e : (T % (d : ℤ)) • u₀ = T • u₀ - (T / d) • ((d : ℤ) • u₀) := by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
            smul_eq_mul, Int.emod_def] <;> ring
        rw [e]
        exact Λ.sub_mem hTmem (Λ.zsmul_mem hdu _)
      exact hmin' _ hmem (by have := Int.emod_nonneg T hdpos.ne'; linarith)
        (Int.emod_lt_of_pos _ hdpos)
    refine ⟨T / d, k, ?_⟩
    have e1 : (T / (d : ℤ)) • ((d : ℤ) • u₀) = T • u₀ := by
      rw [smul_smul, Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hr0)]
    rw [e1, ← hzT]
    exact (sub_add_cancel v (k • w₂)).symm
  -- 记 u = d·u₀，沿 u 方向约化 w₂
  have hcross_u : ∀ v, cross ((d : ℤ) • u₀) v = d * cross u₀ v := fun v => smul_cross u₀ v d
  have hu0 : u₀.1 ≠ 0 ∨ u₀.2 ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hu₀
    simp at hu₀
  set u := (d : ℤ) • u₀ with hu_def
  have hn : 0 < sqn u := by
    have hd0 : (d : ℤ) ≠ 0 := hdpos.ne'
    have e : sqn u = ((d : ℤ) * u₀.1) ^ 2 + ((d : ℤ) * u₀.2) ^ 2 := by
      simp only [sqn, hu_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [e]
    rcases hu0 with h | h
    · have h' : 0 < ((d : ℤ) * u₀.1) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero hd0 h)))
      nlinarith [sq_nonneg ((d : ℤ) * u₀.2)]
    · have h' : 0 < ((d : ℤ) * u₀.2) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero hd0 h)))
      nlinarith [sq_nonneg ((d : ℤ) * u₀.1)]
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = u.1 * w₂.1 + u.2 * w₂.2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (2 * s + sqn u) / (2 * sqn u) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (2 * s + sqn u) % (2 * sqn u) := ⟨_, rfl⟩
  have hn2 : (0 : ℤ) < 2 * sqn u := by linarith
  have hjr : 2 * sqn u * j + r = 2 * s + sqn u := by
    rw [hj, hr]; exact Int.mul_ediv_add_emod _ _
  have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ hn2.ne'
  have hr1 : r < 2 * sqn u := by rw [hr]; exact Int.emod_lt_of_pos _ hn2
  have hcw : cross u (w₂ - j • u) = d * m := by
    rw [cross_sub, cross_smul, cross_self, hcross_u, hcw₂]; ring
  have hcpos : 0 < cross u (w₂ - j • u) := by
    rw [hcw]; exact mul_pos hdpos hm0'
  have hcle : cross u (w₂ - j • u) ≤ Λ.index := by
    rw [hcw]
    have h1 : (m : ℤ) ≤ cross u₀ w₁ := by omega
    calc (d : ℤ) * m ≤ d * cross u₀ w₁ := mul_le_mul_of_nonneg_left h1 hdpos.le
      _ ≤ Λ.index := hd₁
  refine ⟨w₂ - j • u, Λ.sub_mem hw₂ (Λ.zsmul_mem hdu j), hcpos, hcle, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, b, hab⟩ := hbasis₂ v hv
    refine ⟨a + b * j, b, ?_⟩
    rw [hab]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring
  · -- Lagrange 恒等式 |u|²|w|² = (u·w)² + (u × w)²
    have hL : sqn u * sqn (w₂ - j • u) = (s - j * sqn u) ^ 2 + (cross u (w₂ - j • u)) ^ 2 := by
      simp only [sqn, cross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      rw [hs]; ring
    have hD : 2 * (s - j * sqn u) = r - sqn u := by linarith
    have h4 : 4 * (s - j * sqn u) ^ 2 ≤ sqn u ^ 2 := by
      have h5 : (2 * (s - j * sqn u)) ^ 2 ≤ sqn u ^ 2 := by
        rw [hD]
        nlinarith [mul_nonneg hr0 (by linarith : (0 : ℤ) ≤ 2 * sqn u - r)]
      nlinarith
    have hX : (cross u (w₂ - j • u)) ^ 2 ≤ (Λ.index : ℤ) ^ 2 :=
      pow_le_pow_left₀ hcpos.le hcle 2
    nlinarith [hL, h4, hX]

/-! ## 6. Λ_M = ker(ℤ² → (ℤ/M)^×) -/

/-- U = 3^{−r}·2^s（v = (r, s)）时，U − 1 的分子（差一个符号）：2^{s⁺}3^{r⁻} − 3^{r⁺}2^{s⁻}。 -/
def numer (v : ℤ × ℤ) : ℤ :=
  2 ^ v.2.toNat * 3 ^ (-v.1).toNat - 3 ^ v.1.toNat * 2 ^ (-v.2).toNat

/-- 指数向量的 ℓ¹ 范数 |r| + |s|。 -/
def l1 (v : ℤ × ℤ) : ℕ := v.1.natAbs + v.2.natAbs

/-- 2、3 在 (ℤ/M)^× 中的像（不互素时取 1，只是为了让定义对所有 M 有意义）。 -/
noncomputable def unitOf (a M : ℕ) : (ZMod M)ˣ :=
  if h : Nat.Coprime a M then ZMod.unitOfCoprime a h else 1

theorem coe_unitOf {a M : ℕ} (h : Nat.Coprime a M) :
    ((unitOf a M : (ZMod M)ˣ) : ZMod M) = a := by
  rw [unitOf, dif_pos h, ZMod.coe_unitOfCoprime]

/-- φ_M(r, s) = 3^{−r}·2^s ∈ (ℤ/M)^×（写成加法群同态）。 -/
noncomputable def phiM (M : ℕ) : ℤ × ℤ →+ Additive (ZMod M)ˣ :=
  (zmultiplesHom (Additive (ZMod M)ˣ) (Additive.ofMul (unitOf 3 M)⁻¹)).coprod
    (zmultiplesHom (Additive (ZMod M)ˣ) (Additive.ofMul (unitOf 2 M)))

/-- Λ_M = ker φ_M。 -/
noncomputable def LambdaM (M : ℕ) : AddSubgroup (ℤ × ℤ) := (phiM M).ker

theorem toMul_phiM (M : ℕ) (v : ℤ × ℤ) :
    Additive.toMul (phiM M v) = (unitOf 3 M)⁻¹ ^ v.1 * unitOf 2 M ^ v.2 := by
  simp only [phiM, AddMonoidHom.coprod_apply, zmultiplesHom_apply, toMul_add, toMul_zsmul,
    toMul_ofMul]

theorem lg_zpow_eq_iff {G : Type*} [CommGroup G] (a b : G) (r s : ℤ) :
    a ^ r = b ^ s ↔ a ^ r.toNat * b ^ (-s).toNat = b ^ s.toNat * a ^ (-r).toNat := by
  have hr := Int.toNat_sub_toNat_neg r
  have hs := Int.toNat_sub_toNat_neg s
  calc a ^ r = b ^ s ↔
        a ^ ((r.toNat : ℤ) - ((-r).toNat : ℤ)) = b ^ ((s.toNat : ℤ) - ((-s).toNat : ℤ)) := by
        rw [hr, hs]
    _ ↔ _ := by
        rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
          ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]

/-- **(r, s) ∈ Λ_M ⇔ M ∣ num(3^{−r}2^s − 1)**（M 与 6 互素）。 -/
theorem mem_LambdaM_iff {M : ℕ} (h2 : Nat.Coprime 2 M) (h3 : Nat.Coprime 3 M) (v : ℤ × ℤ) :
    v ∈ LambdaM M ↔ (M : ℤ) ∣ numer v := by
  have e1 : v ∈ LambdaM M ↔ unitOf 3 M ^ v.1 = unitOf 2 M ^ v.2 := by
    rw [LambdaM, AddMonoidHom.mem_ker, ← toMul_eq_one, toMul_phiM, inv_zpow, inv_mul_eq_one]
  rw [e1, lg_zpow_eq_iff, Units.ext_iff, numer, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_unitOf h2, coe_unitOf h3]
  push_cast
  try rfl

/-- **[ℤ² : Λ_M] = |φ_M(ℤ²)|**。 -/
theorem index_LambdaM_eq (M : ℕ) : (LambdaM M).index = Nat.card (phiM M).range :=
  AddSubgroup.index_ker (phiM M)

/-- **φ_M(ℤ²) = ⟨2, 3⟩ ⊆ (ℤ/M)^×**。 -/
theorem mem_range_phiM_iff (M : ℕ) (x : Additive (ZMod M)ˣ) :
    x ∈ (phiM M).range ↔
      Additive.toMul x ∈ Subgroup.closure ({unitOf 2 M, unitOf 3 M} : Set (ZMod M)ˣ) := by
  constructor
  · intro hx
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp hx
    rw [toMul_phiM]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
  · intro hx
    have hle : Subgroup.closure ({unitOf 2 M, unitOf 3 M} : Set (ZMod M)ˣ) ≤
        AddSubgroup.toSubgroup' (phiM M).range := by
      rw [Subgroup.closure_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rw [SetLike.mem_coe, AddSubgroup.mem_toSubgroup', AddMonoidHom.mem_range]
      rcases hy with rfl | rfl
      · refine ⟨(0, 1), Additive.toMul.injective ?_⟩
        rw [toMul_phiM, toMul_ofMul]
        simp
      · refine ⟨(-1, 0), Additive.toMul.injective ?_⟩
        rw [toMul_phiM, toMul_ofMul]
        simp
    have h := hle hx
    rw [AddSubgroup.mem_toSubgroup', ofMul_toMul] at h
    exact h

theorem numer_ne_zero {v : ℤ × ℤ} (hv : v ≠ 0) : numer v ≠ 0 := by
  intro h
  rw [numer, sub_eq_zero] at h
  have h' : 2 ^ v.2.toNat * 3 ^ (-v.1).toNat = 3 ^ v.1.toNat * 2 ^ (-v.2).toNat := by
    exact_mod_cast h
  have hodd : ∀ n : ℕ, ¬ 2 ∣ 3 ^ n := fun n hd => by
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
    norm_num at this
  apply hv
  have hs : v.2 = 0 := by
    by_contra hs0
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have e1 : v.2.toNat = 0 := by omega
      rw [e1, pow_zero, one_mul] at h'
      apply hodd (-v.1).toNat
      rw [h']
      exact Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _
    · have e1 : (-v.2).toNat = 0 := by omega
      rw [e1, pow_zero, mul_one] at h'
      apply hodd v.1.toNat
      rw [← h']
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have hr : v.1 = 0 := by
    have e1 : v.2.toNat = 0 := by omega
    have e2 : (-v.2).toNat = 0 := by omega
    rw [e1, e2, pow_zero, one_mul, mul_one] at h'
    have h3 : (-v.1).toNat = v.1.toNat := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h'
    omega
  ext <;> simp [hr, hs]

theorem abs_numer_le (v : ℤ × ℤ) : |numer v| ≤ 3 ^ l1 v := by
  have hA : (2 : ℤ) ^ v.2.toNat * 3 ^ (-v.1).toNat ≤ 3 ^ l1 v := by
    calc (2 : ℤ) ^ v.2.toNat * 3 ^ (-v.1).toNat ≤ 3 ^ v.2.toNat * 3 ^ (-v.1).toNat :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
            (by positivity)
      _ = 3 ^ (v.2.toNat + (-v.1).toNat) := (pow_add _ _ _).symm
      _ ≤ 3 ^ l1 v := pow_le_pow_right₀ (by norm_num) (by unfold l1; omega)
  have hB : (3 : ℤ) ^ v.1.toNat * 2 ^ (-v.2).toNat ≤ 3 ^ l1 v := by
    calc (3 : ℤ) ^ v.1.toNat * 2 ^ (-v.2).toNat ≤ 3 ^ v.1.toNat * 3 ^ (-v.2).toNat :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
            (by positivity)
      _ = 3 ^ (v.1.toNat + (-v.2).toNat) := (pow_add _ _ _).symm
      _ ≤ 3 ^ l1 v := pow_le_pow_right₀ (by norm_num) (by unfold l1; omega)
  have hA0 : (0 : ℤ) ≤ 2 ^ v.2.toNat * 3 ^ (-v.1).toNat := by positivity
  have hB0 : (0 : ℤ) ≤ 3 ^ v.1.toNat * 2 ^ (-v.2).toNat := by positivity
  rw [numer, abs_le]
  constructor <;> linarith

theorem l1_cast (v : ℤ × ℤ) : ((l1 v : ℕ) : ℝ) = |(v.1 : ℝ)| + |(v.2 : ℝ)| := by
  rw [l1, Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

theorem sqn_l1 (v : ℤ × ℤ) : ((sqn v : ℤ) : ℝ) ≤ ((l1 v : ℕ) : ℝ) ^ 2 ∧
    ((l1 v : ℕ) : ℝ) ^ 2 ≤ 2 * ((sqn v : ℤ) : ℝ) := by
  rw [l1_cast]
  simp only [sqn]
  push_cast
  have h1 := sq_abs (v.1 : ℝ)
  have h2 := sq_abs (v.2 : ℝ)
  have h3 := abs_nonneg (v.1 : ℝ)
  have h4 := abs_nonneg (v.2 : ℝ)
  constructor
  · nlinarith [mul_nonneg h3 h4]
  · nlinarith [sq_nonneg (|(v.1 : ℝ)| - |(v.2 : ℝ)|)]

/-! ## 7. 外部假设：Corvaja–Zannier，以及归约 -/

/-- **Corvaja–Zannier（假设，S = {2, 3} 的 gcd 界）**：∀ η > 0 ∃ C，
对乘法无关的 U = 3^{−r}2^s、V = 3^{−r'}2^{s'}（叉积 ≠ 0），
ln gcd(num(U − 1), num(V − 1)) ≤ η·max(|r| + |s|, |r'| + |s'|) + C。 -/
def CorvajaZannier23 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ u w : ℤ × ℤ, cross u w ≠ 0 →
    Real.log (Int.gcd (numer u) (numer w)) ≤ η * ((max (l1 u) (l1 w) : ℕ) : ℝ) + C

-- 证明很长、nlinarith 较多，整条定理共用一份心跳预算，默认的 200000 不够。
set_option maxHeartbeats 1000000 in
/-- **归约（一致形式）**：在 `CorvajaZannier23` 下，对任意 c > 0、K ≥ 0，存在 R₀，使得
R ≥ R₀、3^R < 2^S、S ≤ 2R、M ∣ 2^S − 3^R、ln M ≥ cR 时，[ℤ² : Λ_M] > K·R²。 -/
theorem index_large_of_CZ (hCZ : CorvajaZannier23) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ R₀ : ℕ, ∀ R S M : ℕ, R₀ ≤ R → 3 ^ R < 2 ^ S → S ≤ 2 * R → M ∣ 2 ^ S - 3 ^ R →
      c * R ≤ Real.log M → K * (R : ℝ) ^ 2 < (LambdaM M).index := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = K / c := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg hK hc.le
  have hKκ : K = κ * c := by rw [hκ, div_mul_cancel₀ K hc.ne']
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 3 + 4 * κ := ⟨_, rfl⟩
  have hB3 : 3 ≤ B := by rw [hB]; linarith
  have hB0 : 0 < B := by linarith
  have hη : 0 < c / (2 * B) := div_pos hc (by linarith)
  obtain ⟨C, hC⟩ := hCZ (c / (2 * B)) hη
  refine ⟨⌈2 * |C| / c⌉₊ + 1, fun R S M hR hlt hS hMD hlog => ?_⟩
  by_contra hcon
  push Not at hcon
  -- R 的大小
  have hR1 : 1 ≤ R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hRbig : 2 * |C| / c < R := by
    have h1 := Nat.le_ceil (2 * |C| / c)
    have h2 : ((⌈2 * |C| / c⌉₊ + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
    push_cast at h2
    linarith
  obtain ⟨h2M, h3M⟩ := lg_coprime_of_dvd hR1 hlt hMD
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hlog
      have := mul_pos hc (by linarith : (0 : ℝ) < R)
      linarith
    · exact h
  have hN0 : (LambdaM M).index ≠ 0 := by
    haveI : NeZero M := ⟨hMpos.ne'⟩
    rw [LambdaM, AddSubgroup.index_ker]
    exact Nat.card_pos.ne'
  -- x = (R, S) ∈ Λ_M
  have hnumx : numer ((R : ℤ), (S : ℤ)) = (2 : ℤ) ^ S - 3 ^ R := by
    have e1 : ((S : ℤ)).toNat = S := Int.toNat_natCast S
    have e2 : (-(R : ℤ)).toNat = 0 := by omega
    have e3 : ((R : ℤ)).toNat = R := Int.toNat_natCast R
    have e4 : (-(S : ℤ)).toNat = 0 := by omega
    simp only [numer, e1, e2, e3, e4, pow_zero, mul_one]
  have hxΛ : ((R : ℤ), (S : ℤ)) ∈ LambdaM M := by
    rw [mem_LambdaM_iff h2M h3M, hnumx]
    have h1 : ((2 ^ S - 3 ^ R : ℕ) : ℤ) = (2 : ℤ) ^ S - 3 ^ R := by
      exact_mod_cast (Nat.cast_sub hlt.le : ((2 ^ S - 3 ^ R : ℕ) : ℤ) =
        ((2 ^ S : ℕ) : ℤ) - ((3 ^ R : ℕ) : ℤ))
    rw [← h1]
    exact Int.natCast_dvd_natCast.mpr hMD
  -- (R, S) = g·(a₀, b₀)，gcd(a₀, b₀) = 1
  have hgpos : 0 < Int.gcd (R : ℤ) (S : ℤ) :=
    Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast (show R ≠ 0 by omega))
  obtain ⟨g, a₀, b₀, hg, hgcd, hRa, hSb⟩ := Int.exists_gcd_one' hgpos
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg
  have ha₀ : 0 ≤ a₀ := by
    by_contra h
    push Not at h
    have h1 : a₀ * (g : ℤ) < 0 := mul_neg_of_neg_of_pos h hgz
    have h2 : (0 : ℤ) ≤ R := Nat.cast_nonneg R
    linarith
  have hb₀ : 0 ≤ b₀ := by
    by_contra h
    push Not at h
    have h1 : b₀ * (g : ℤ) < 0 := mul_neg_of_neg_of_pos h hgz
    have h2 : (0 : ℤ) ≤ S := Nat.cast_nonneg S
    linarith
  have hgx : (g : ℤ) • ((a₀, b₀) : ℤ × ℤ) = ((R : ℤ), (S : ℤ)) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [hRa]; ring
    · rw [hSb]; ring
  -- Λ_M 在 (a₀, b₀) 射线上的本原向量 u = d·(a₀, b₀)
  have hex : ∃ t : ℕ, 0 < t ∧ (t : ℤ) • ((a₀, b₀) : ℤ × ℤ) ∈ LambdaM M :=
    ⟨g, hg, by rw [hgx]; exact hxΛ⟩
  obtain ⟨hd0, hdΛ⟩ := Nat.find_spec hex
  have hdg : Nat.find hex ≤ g := Nat.find_min' hex ⟨hg, by rw [hgx]; exact hxΛ⟩
  have hmin : ∀ t : ℕ, 0 < t → t < Nat.find hex →
      (t : ℤ) • ((a₀, b₀) : ℤ × ℤ) ∉ LambdaM M :=
    fun t ht htd hmem => Nat.find_min hex htd ⟨ht, hmem⟩
  generalize Nat.find hex = d at hd0 hdΛ hdg hmin
  obtain ⟨w, hwΛ, hcr, _, _, hnorm⟩ := lattice_basis (LambdaM M) hN0 hgcd hd0 hdΛ hmin
  set u : ℤ × ℤ := (d : ℤ) • ((a₀, b₀) : ℤ × ℤ) with hu_def
  have hu1 : u.1 = (d : ℤ) * a₀ := by simp only [hu_def, Prod.smul_fst, smul_eq_mul]
  have hu2 : u.2 = (d : ℤ) * b₀ := by simp only [hu_def, Prod.smul_snd, smul_eq_mul]
  have huM : (M : ℤ) ∣ numer u := (mem_LambdaM_iff h2M h3M u).mp hdΛ
  have hwM : (M : ℤ) ∣ numer w := (mem_LambdaM_iff h2M h3M w).mp hwΛ
  have hu_ne : u ≠ 0 := by
    intro h0
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
    have e1 : (d : ℤ) * a₀ = 0 := by rw [← hu1, h0]; rfl
    have e2 : (d : ℤ) * b₀ = 0 := by rw [← hu2, h0]; rfl
    have ha : a₀ = 0 := (mul_eq_zero.mp e1).resolve_left hd'
    have hb : b₀ = 0 := (mul_eq_zero.mp e2).resolve_left hd'
    rw [ha, hb] at hgcd
    simp at hgcd
  -- |u|₁ ≥ cR/2
  have hnu : numer u ≠ 0 := numer_ne_zero hu_ne
  have hMu : (M : ℤ) ≤ |numer u| := Int.le_of_dvd (abs_pos.mpr hnu) ((dvd_abs _ _).mpr huM)
  have hMl : (M : ℝ) ≤ (3 : ℝ) ^ (l1 u) := by
    have h : (M : ℤ) ≤ 3 ^ l1 u := hMu.trans (abs_numer_le u)
    exact_mod_cast h
  have hlu : c * R / 2 ≤ ((l1 u : ℕ) : ℝ) := by
    have h1 : Real.log M ≤ ((l1 u : ℕ) : ℝ) * Real.log 3 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast hMpos) hMl
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have h0 : (0 : ℝ) ≤ ((l1 u : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- |u|₁ ≤ R + S ≤ 3R
  have hlu3 : ((l1 u : ℕ) : ℝ) ≤ 3 * R := by
    rw [l1_cast, hu1, hu2]
    push_cast
    have hdg' : (d : ℝ) ≤ g := by exact_mod_cast hdg
    have ha' : (0 : ℝ) ≤ a₀ := by exact_mod_cast ha₀
    have hb' : (0 : ℝ) ≤ b₀ := by exact_mod_cast hb₀
    have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hRa' : (R : ℝ) = a₀ * g := by exact_mod_cast hRa
    have hSb' : (S : ℝ) = b₀ * g := by exact_mod_cast hSb
    have hS' : (S : ℝ) ≤ 2 * R := by exact_mod_cast hS
    rw [abs_of_nonneg (mul_nonneg hd' ha'), abs_of_nonneg (mul_nonneg hd' hb')]
    nlinarith
  -- 若 N ≤ K R²，则 |w|₁ ≤ B R
  have hnormR : 4 * ((sqn u : ℤ) : ℝ) * ((sqn w : ℤ) : ℝ) ≤
      ((sqn u : ℤ) : ℝ) ^ 2 + 4 * (((LambdaM M).index : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hnorm
  obtain ⟨hQu1, hQu2⟩ := sqn_l1 u
  obtain ⟨_, hQw2⟩ := sqn_l1 w
  have hN0' : (0 : ℝ) ≤ (((LambdaM M).index : ℕ) : ℝ) := Nat.cast_nonneg _
  have hNK : (((LambdaM M).index : ℕ) : ℝ) ≤ κ * c * R ^ 2 := by rw [← hKκ]; exact hcon
  have hQu_lo : c ^ 2 * R ^ 2 / 8 ≤ ((sqn u : ℤ) : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity) hlu 2
    have e : (c * R / 2) ^ 2 = c ^ 2 * R ^ 2 / 4 := by ring
    linarith
  have hQu_hi : ((sqn u : ℤ) : ℝ) ≤ 9 * R ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hlu3 2
    have e : (3 * (R : ℝ)) ^ 2 = 9 * R ^ 2 := by ring
    linarith
  have hQu0 : 0 < ((sqn u : ℤ) : ℝ) := by
    have : 0 < c ^ 2 * R ^ 2 / 8 := by positivity
    linarith
  have hQw : ((sqn w : ℤ) : ℝ) ≤ (9 / 4 + 8 * κ ^ 2) * R ^ 2 := by
    have h1 : (((LambdaM M).index : ℕ) : ℝ) ^ 2 ≤ κ ^ 2 * c ^ 2 * R ^ 4 := by
      calc (((LambdaM M).index : ℕ) : ℝ) ^ 2 ≤ (κ * c * R ^ 2) ^ 2 :=
            pow_le_pow_left₀ hN0' hNK 2
        _ = κ ^ 2 * c ^ 2 * R ^ 4 := by ring
    have p1 : ((sqn u : ℤ) : ℝ) ^ 2 ≤ 9 * R ^ 2 * ((sqn u : ℤ) : ℝ) := by nlinarith
    have p2 : 4 * κ ^ 2 * c ^ 2 * R ^ 4 ≤ 32 * κ ^ 2 * R ^ 2 * ((sqn u : ℤ) : ℝ) := by
      have h0 : 0 ≤ 4 * κ ^ 2 * R ^ 2 := by positivity
      have h3 : c ^ 2 * R ^ 2 ≤ 8 * ((sqn u : ℤ) : ℝ) := by linarith
      nlinarith
    have h2 : 4 * ((sqn u : ℤ) : ℝ) * ((sqn w : ℤ) : ℝ) ≤
        4 * ((sqn u : ℤ) : ℝ) * ((9 / 4 + 8 * κ ^ 2) * R ^ 2) := by
      -- hnormR + p1 + 4·h1 + p2 的线性组合（单项式当原子），不需要 nlinarith。
      linarith [hnormR, h1, p1, p2]
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hlw : ((l1 w : ℕ) : ℝ) ≤ B * R := by
    have h3 : (9 / 2 + 16 * κ ^ 2) * R ^ 2 ≤ (B * R) ^ 2 := by
      have hR2 : 0 ≤ (9 / 2 + 24 * κ) * (R : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have e : (B * R) ^ 2 =
          (9 / 2 + 16 * κ ^ 2) * R ^ 2 + (9 / 2 + 24 * κ) * (R : ℝ) ^ 2 := by
        rw [hB]; ring
      rw [e]; linarith
    -- (l1 w)² ≤ 2·sqn w ≤ (9/2 + 16κ²)R² ≤ (BR)²
    have h1 : ((l1 w : ℕ) : ℝ) ^ 2 ≤ (B * R) ^ 2 := by linarith [hQw2, hQw, h3]
    have h0 : 0 ≤ B * R := mul_nonneg hB0.le (Nat.cast_nonneg R)
    first
      | exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h0 two_ne_zero).mp h1
      | exact le_of_sq_le_sq h1 h0
      | nlinarith [Nat.cast_nonneg (α := ℝ) (l1 w)]
  -- 代入 Corvaja–Zannier
  have hmax : ((max (l1 u) (l1 w) : ℕ) : ℝ) ≤ B * R := by
    rw [Nat.cast_max]
    exact max_le (by nlinarith) hlw
  have hgcd_pos : 0 < Int.gcd (numer u) (numer w) := Int.gcd_pos_of_ne_zero_left _ hnu
  have hMg : M ≤ Int.gcd (numer u) (numer w) := Nat.le_of_dvd hgcd_pos (Int.dvd_gcd huM hwM)
  have hlogM : Real.log M ≤ Real.log (Int.gcd (numer u) (numer w)) :=
    Real.log_le_log (by exact_mod_cast hMpos) (by exact_mod_cast hMg)
  have hchain : c * R ≤ c / (2 * B) * (B * R) + C := by
    calc c * R ≤ Real.log M := hlog
      _ ≤ Real.log (Int.gcd (numer u) (numer w)) := hlogM
      _ ≤ c / (2 * B) * ((max (l1 u) (l1 w) : ℕ) : ℝ) + C := hC u w hcr.ne'
      _ ≤ c / (2 * B) * (B * R) + C := by
        have := mul_le_mul_of_nonneg_left hmax hη.le
        linarith
  have e : c / (2 * B) * (B * R) = c * R / 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_pos two_pos hB0).ne' (by norm_num)]
    ring
  rw [e] at hchain
  have hC' : C ≤ |C| := le_abs_self C
  have hR2 : (R : ℝ) ≤ 2 * |C| / c := by
    rw [le_div_iff₀ hc]; linarith
  linarith

/-- **归约（M = q_L·rad q_L）**：在 `CorvajaZannier23` 下，E_large ≥ cR ⇒ [ℤ² : Λ_M] > K·R²（R 足够大）。 -/
theorem index_packM_large_of_CZ (hCZ : CorvajaZannier23) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ R₀ : ℕ, ∀ R S P : ℕ, R₀ ≤ R → 3 ^ R < 2 ^ S → S ≤ 2 * R →
      c * R ≤ excessLarge P (2 ^ S - 3 ^ R) →
      K * (R : ℝ) ^ 2 < (LambdaM (packM P (2 ^ S - 3 ^ R))).index := by
  obtain ⟨R₀, h⟩ := index_large_of_CZ hCZ hc hK
  exact ⟨R₀, fun R S P hR hlt hS hE =>
    h R S _ hR hlt hS (packM_dvd P _) (hE.trans (excessLarge_le_log_packM P _))⟩

/-- **归约（序列形式）**：在 `CorvajaZannier23` 下，沿任意满足 E_large ≥ cR 的序列（R → ∞），
|⟨2, 3⟩ mod q_L·rad q_L| / R² = [ℤ² : Λ_M] / R² → ∞。 -/
theorem tendsto_index_packM_of_CZ (hCZ : CorvajaZannier23) {c : ℝ} (hc : 0 < c)
    (Rs Ss Ps : ℕ → ℕ) (hRs : Filter.Tendsto Rs Filter.atTop Filter.atTop)
    (hlt : ∀ k, 3 ^ Rs k < 2 ^ Ss k) (hS : ∀ k, Ss k ≤ 2 * Rs k)
    (hE : ∀ k, c * Rs k ≤ excessLarge (Ps k) (2 ^ Ss k - 3 ^ Rs k)) :
    Filter.Tendsto
      (fun k => ((LambdaM (packM (Ps k) (2 ^ Ss k - 3 ^ Rs k))).index : ℝ) / (Rs k : ℝ) ^ 2)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨R₀, h⟩ := index_packM_large_of_CZ hCZ hc (le_max_right b 0)
  filter_upwards [Filter.tendsto_atTop.mp hRs (max R₀ 1)] with k hk
  have hR1 : (1 : ℝ) ≤ Rs k := by exact_mod_cast le_of_max_le_right hk
  have hlt' := h (Rs k) (Ss k) (Ps k) (le_of_max_le_left hk) (hlt k) (hS k) (hE k)
  rw [le_div_iff₀ (pow_pos (by linarith) 2)]
  have : b * (Rs k : ℝ) ^ 2 ≤ max b 0 * (Rs k : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left b 0) (sq_nonneg _)
  linarith

end Collatz
