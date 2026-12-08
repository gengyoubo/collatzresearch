import Mathlib
import CollatzLean.G4Small

/-!
# G4.1：指数矩 Z_t(T) 对每个 t > 0 发散（以光滑移位素数定理为假设）

记 D = 2^S − 3^R，E(D) = Σ_{p ∣ D} (v_p(D) − 1)·ln p = ln D − ln rad D（`excess`，见 `G4Small.lean`）。
在 G4 区域 3^R < 2^S ≤ (16/5)^R、R ≤ T 上定义

  Z_t(T) = (1/N(T)) Σ e^{t·E(D)} = (1/N(T)) Σ (D / rad D)^t，  N(T) = 区域中坐标的个数。

**G4.1**（`G4_1`）：对每个 t > 0，Z_t(T) → ∞（T → ∞）。

## 假设

`SmoothShiftedPrimes δ σ`：对任意大的 x，(2x, 5x] 中满足 P⁺(p − 1) ≤ x^δ 的素数 p 至少有 x^{1−σ} 个。
这是 OpenAI 预印本 *Weighted dilation graphs, smooth shifted primes and totient fibers*
（2026-09-24）的 Theorem 1.2（这里只用到「x 可以任意大」，比原定理弱）。
该定理没有经过同行评审，它的外部 Lean 形式化也没有人审核过，所以这里**只把它当作假设**，
处理方式同 `YuBound`、`RhinBound`。

## 结论

* `tendsto_Zt_of_SSP`：0 ≤ δ、0 ≤ σ、δ + σ < t ≤ 1 且 `SmoothShiftedPrimes δ σ` ⇒ Z_t(T) → ∞。
* `Zt_mono`：t' ≤ t ⇒ Z_{t'}(T) ≤ Z_t(T)（因为 E ≥ 0）。
* `G4_1_of_SSP`：所有 δ, σ > 0 都满足假设 ⇒ **G4.1**。

只需要某一对 (δ, σ) 的假设，就得到所有 t > δ + σ 的发散；所以 t > 0.3 左右的发散只需要
Baker–Harman 型的经典结果（需要先把它改写成这里的区间形式，这一步没有写进 Lean）。

## 证明结构

1. `sum_powerset_le_exp`（逐点）：取有限素数集 Q，
   e^{t·E(D)} ≥ ∏_{p ∈ Q, p² ∣ D} p^t = Σ_{s ⊆ Q, ∀ p ∈ s, p² ∣ D} ∏_{p ∈ s} (p^t − 1)。
2. `pow_modEq_one_sq`：若 p − 1 ∣ B、p ∣ q，则 a^{Bq} ≡ 1 (mod p²)（Euler 定理，φ(p²) = p(p−1)）。
   所以条件「∀ p ∈ s, p² ∣ D」对 R、S 都以 M = B·∏Q 为周期。
3. `card_resSet`（剩余类计数）：[0, M)² 中满足条件的剩余类 H_s 满足 M² ≤ B²·d_s·|H_s|，d_s = ∏ s。
   证明用 Cauchy–Schwarz：映射 (i, j) ↦ 2^{Bi}·3^{B(q−j)} mod d_s² 的取值都 ≡ 1 (mod d_s)，
   至多 d_s 个；值相同的两点之差落在 H_s 里。这里**不需要**各素数相互独立：
   这正是「d_s 很大、B 很小」时 1/(B²·d_s) 远大于独立模型 ∏ 1/(p·h(p)) 的原因。
4. `region_count`：周期为 M 的条件在 G4 区域中所占比例至少是 |H|/(4M²)（T 足够大）。
5. `exists_Q_of_SSP`（解析部分）：取 Q = 假设给出的素数集、B = (⌊x^δ⌋!)^{⌊log₂ 5x⌋}，则
   ∏_{p ∈ Q} (1 + (p^t − 1)/p) ≥ L·B²（x 足够大）：左边 ≥ exp(x^{t−σ}/20)，
   B² ≤ exp(4 x^δ ln²(5x))，而 t − σ > δ。
6. 合起来：Z_t(T) ≥ Σ_{s ⊆ Q} ∏_{p ∈ s}(p^t − 1) · 1/(4B²·d_s) = (1/(4B²))·∏_{p ∈ Q}(1 + (p^t−1)/p) ≥ L/4。

**已写入 Lean（待 CI 编译确认）。**
-/

namespace Collatz

open Finset

/-! ## 定义 -/

/-- G4 区域（R ≤ T）：3^R < 2^S 且 5^R·2^S ≤ 16^R（即 2^S ≤ (16/5)^R）。
这两个条件蕴含 R ≥ 1、S ≥ 1、S ≤ 2R，所以 range 的范围已经足够。 -/
def g4Region (T : ℕ) : Finset (ℕ × ℕ) :=
  (range (T + 1) ×ˢ range (2 * T + 1)).filter
    (fun x => 3 ^ x.1 < 2 ^ x.2 ∧ 5 ^ x.1 * 2 ^ x.2 ≤ 16 ^ x.1)

/-- 指数矩 Z_t(T) = (1/N(T)) Σ e^{t·E(2^S − 3^R)}。 -/
noncomputable def Zt (t : ℝ) (T : ℕ) : ℝ :=
  (∑ x ∈ g4Region T, Real.exp (t * excess (2 ^ x.2 - 3 ^ x.1))) / (g4Region T).card

/-- **G4.1**：对每个 t > 0，Z_t(T) → ∞。 -/
def G4_1 : Prop := ∀ t : ℝ, 0 < t → Filter.Tendsto (Zt t) Filter.atTop Filter.atTop

/-- **光滑移位素数供给（假设）**：对任意 X，存在 x ≥ X，使 (2x, 5x] 中满足
「p − 1 的素因子都 ≤ x^δ」的素数至少有 x^{1−σ} 个。 -/
def SmoothShiftedPrimes (δ σ : ℝ) : Prop :=
  ∀ X : ℕ, ∃ x : ℕ, X ≤ x ∧
    (x : ℝ) ^ (1 - σ) ≤
      (((Ioc (2 * x) (5 * x)).filter
        (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ ⌊(x : ℝ) ^ δ⌋₊)).card : ℝ)

/-! ## e^{t·E} = (D / rad D)^t，E ≥ 0 -/

theorem exp_mul_excess {D : ℕ} (hD : D ≠ 0) (t : ℝ) :
    Real.exp (t * excess D) = ((D : ℝ) / (UniqueFactorizationMonoid.radical D : ℕ)) ^ t := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hr : (0 : ℝ) < (UniqueFactorizationMonoid.radical D : ℕ) := by
    exact_mod_cast Nat.radical_pos D
  rw [excess_eq, ← Real.log_div hD'.ne' hr.ne', Real.rpow_def_of_pos (div_pos hD' hr), mul_comm]

theorem excess_nonneg (D : ℕ) : 0 ≤ excess D := by
  unfold excess
  refine Finset.sum_nonneg fun p hp => ?_
  have h0 : D.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
  have h1 : (1 : ℝ) ≤ D.factorization p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

/-! ## 第 1 步：逐点下界 -/

theorem sum_log_le_excess {D : ℕ} (hD : D ≠ 0) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ∑ p ∈ Q.filter (fun p => p ^ 2 ∣ D), Real.log p ≤ excess D := by
  unfold excess
  calc ∑ p ∈ Q.filter (fun p => p ^ 2 ∣ D), Real.log p
      ≤ ∑ p ∈ Q.filter (fun p => p ^ 2 ∣ D), ((D.factorization p : ℝ) - 1) * Real.log p := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_filter] at hp
        have h2 : 2 ≤ D.factorization p := ((hQ p hp.1).pow_dvd_iff_le_factorization hD).mp hp.2
        have h2' : (2 : ℝ) ≤ D.factorization p := by exact_mod_cast h2
        have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        nlinarith
    _ ≤ ∑ p ∈ D.primeFactors, ((D.factorization p : ℝ) - 1) * Real.log p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp
          exact Nat.mem_primeFactors.mpr
            ⟨hQ p hp.1, (dvd_pow_self p two_ne_zero).trans hp.2, hD⟩
        · intro p hp _
          have h0 : D.factorization p ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
          have h1 : (1 : ℝ) ≤ D.factorization p := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
          exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

/-- **逐点下界**：e^{t·E(D)} ≥ Σ_{s ⊆ Q} [∀ p ∈ s, p² ∣ D]·∏_{p ∈ s} (p^t − 1)。 -/
theorem sum_powerset_le_exp {D : ℕ} (hD : D ≠ 0) {t : ℝ} (ht : 0 ≤ t) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) :
    ∑ s ∈ Q.powerset, (if ∀ p ∈ s, p ^ 2 ∣ D then ∏ p ∈ s, ((p : ℝ) ^ t - 1) else 0)
      ≤ Real.exp (t * excess D) := by
  have e1 : ∑ s ∈ Q.powerset, (if ∀ p ∈ s, p ^ 2 ∣ D then ∏ p ∈ s, ((p : ℝ) ^ t - 1) else 0)
      = ∏ p ∈ Q, (1 + (if p ^ 2 ∣ D then (p : ℝ) ^ t - 1 else 0)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_ite_zero]
  have e2 : ∏ p ∈ Q, (1 + (if p ^ 2 ∣ D then (p : ℝ) ^ t - 1 else 0))
      = Real.exp (t * ∑ p ∈ Q.filter (fun p => p ^ 2 ∣ D), Real.log p) := by
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    split_ifs
    · rw [add_sub_cancel, Real.rpow_def_of_pos hp0, mul_comm]
    · rw [add_zero]
  rw [e1, e2]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_log_le_excess hD Q hQ) ht)

/-! ## 第 2 步：周期 -/

theorem coprime_of_prime_ge_five {a p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a = 2 ∨ a = 3) :
    Nat.Coprime a p := by
  rcases ha with rfl | rfl
  · exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  · exact (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)

/-- Fermat：p − 1 ∣ B ⇒ a^B ≡ 1 (mod p)。 -/
theorem pow_modEq_one_of_prime {a p B : ℕ} (hp : p.Prime) (hap : Nat.Coprime a p)
    (hB : p - 1 ∣ B) : a ^ B ≡ 1 [MOD p] := by
  obtain ⟨k, rfl⟩ := hB
  have h := Nat.ModEq.pow_totient hap
  rw [Nat.totient_prime hp] at h
  have h2 := h.pow k
  rw [one_pow, ← pow_mul] at h2
  exact h2

/-- Euler（φ(p²) = p(p − 1)）：p − 1 ∣ B、p ∣ q ⇒ a^{Bq} ≡ 1 (mod p²)。 -/
theorem pow_modEq_one_sq {a p B q : ℕ} (hp : p.Prime) (hap : Nat.Coprime a p)
    (hB : p - 1 ∣ B) (hq : p ∣ q) : a ^ (B * q) ≡ 1 [MOD p ^ 2] := by
  have hcop : Nat.Coprime a (p ^ 2) := Nat.Coprime.pow_right 2 hap
  have h := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime_pow hp (by norm_num : 0 < 2)] at h
  have hdvd : p ^ (2 - 1) * (p - 1) ∣ B * q := by
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_comm]
    exact mul_dvd_mul hB hq
  obtain ⟨k, hk⟩ := hdvd
  have h2 := h.pow k
  rw [one_pow, ← pow_mul, ← hk] at h2
  exact h2

/-- u^q ≡ 1 ⇒ u^e ≡ u^{e mod q}。 -/
theorem pow_modEq_pow_mod {u q m : ℕ} (hu : u ^ q ≡ 1 [MOD m]) (e : ℕ) :
    u ^ e ≡ u ^ (e % q) [MOD m] := by
  have h := (hu.pow (e / q)).mul_right (u ^ (e % q))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

/-! ## 第 3 步：剩余类计数（Cauchy–Schwarz） -/

/-- 剩余类集合 H_s ⊆ [0, M)²：满足 ∀ p ∈ s, 3^a ≡ 2^b (mod p²) 的 (a, b)。 -/
def resSet (s : Finset ℕ) (M : ℕ) : Finset (ℕ × ℕ) :=
  (range M ×ˢ range M).filter (fun ab => ∀ p ∈ s, 3 ^ ab.1 ≡ 2 ^ ab.2 [MOD p ^ 2])

/-- Cauchy–Schwarz：|Ω|² ≤ |F(Ω)|·#{(ω, ω') ∈ Ω² : F ω = F ω'}。 -/
theorem card_sq_le_card_image_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Ω : Finset α) (F : α → β) :
    Ω.card ^ 2 ≤ (Ω.image F).card * ((Ω ×ˢ Ω).filter (fun x => F x.1 = F x.2)).card := by
  have hΩ : Ω.card = ∑ y ∈ Ω.image F, (Ω.filter (fun a => F a = y)).card :=
    Finset.card_eq_sum_card_image F Ω
  have hmaps : Set.MapsTo (fun x : α × α => F x.1)
      ↑((Ω ×ˢ Ω).filter (fun x => F x.1 = F x.2)) ↑(Ω.image F) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
    rw [Finset.mem_coe]
    exact Finset.mem_image_of_mem F hx.1.1
  have hP : ((Ω ×ˢ Ω).filter (fun x => F x.1 = F x.2)).card =
      ∑ y ∈ Ω.image F, (Ω.filter (fun a => F a = y)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hy⟩
      exact ⟨⟨ha, hy⟩, hb, hab.symm.trans hy⟩
    · rintro ⟨⟨ha, hya⟩, hb, hyb⟩
      exact ⟨⟨⟨ha, hb⟩, hya.trans hyb.symm⟩, hya⟩
  rw [hP, hΩ]
  exact sq_sum_le_card_mul_sum_sq

/-- 核心计数：设 u ≡ w ≡ 1 (mod d)、对 p ∈ s 有 u^q ≡ w^q ≡ 1 (mod p²)、p ∣ d，
则 [0, q)² 中满足 ∀ p ∈ s, w^j ≡ u^i (mod p²) 的 (i, j) 至少有 q²/d 个。 -/
theorem card_good_ge {s : Finset ℕ} {u w q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hu1 : u ≡ 1 [MOD d]) (hw1 : w ≡ 1 [MOD d])
    (huq : ∀ p ∈ s, u ^ q ≡ 1 [MOD p ^ 2]) (hwq : ∀ p ∈ s, w ^ q ≡ 1 [MOD p ^ 2])
    (hpd : ∀ p ∈ s, p ∣ d) :
    q ^ 2 ≤ d * ((range q ×ˢ range q).filter
      (fun ω => ∀ p ∈ s, w ^ ω.2 ≡ u ^ ω.1 [MOD p ^ 2])).card := by
  -- 记号
  have hd2 : 0 < d ^ 2 := by positivity
  have hΩcard : (range q ×ˢ range q).card = q * q := by
    rw [Finset.card_product, Finset.card_range]
  -- F(i, j) = u^i·w^{q−j} mod d²
  have hY : ((range q ×ˢ range q).image
      (fun ω : ℕ × ℕ => (u ^ ω.1 * w ^ (q - ω.2)) % (d ^ 2))).card ≤ d := by
    have key : ∀ z ∈ (range q ×ˢ range q).image
        (fun ω : ℕ × ℕ => (u ^ ω.1 * w ^ (q - ω.2)) % (d ^ 2)), z < d * d ∧ z % d = 1 % d := by
      intro z hz
      obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨?_, ?_⟩
      · rw [← sq]; exact Nat.mod_lt _ hd2
      · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self d two_ne_zero)]
        have h := (hu1.pow ω.1).mul (hw1.pow (q - ω.2))
        rw [one_pow, one_pow, one_mul] at h
        exact h
    calc _ ≤ (range d).card := by
          refine Finset.card_le_card_of_injOn (fun z => z / d) ?_ ?_
          · intro z hz
            rw [Finset.mem_coe] at hz
            rw [Finset.mem_coe, Finset.mem_range]
            exact (Nat.div_lt_iff_lt_mul hd).mpr (key z hz).1
          · intro z₁ hz₁ z₂ hz₂ h
            rw [Finset.mem_coe] at hz₁ hz₂
            have e₁ := (key z₁ hz₁).2
            have e₂ := (key z₂ hz₂).2
            simp only at h
            calc z₁ = d * (z₁ / d) + z₁ % d := (Nat.div_add_mod z₁ d).symm
              _ = d * (z₂ / d) + z₂ % d := by rw [h, e₁, e₂]
              _ = z₂ := Nat.div_add_mod z₂ d
      _ = d := Finset.card_range d
  -- 值相同的两点之差落在 G 里
  have hP : ((range q ×ˢ range q) ×ˢ (range q ×ˢ range q)).filter
        (fun x => (u ^ x.1.1 * w ^ (q - x.1.2)) % (d ^ 2) =
          (u ^ x.2.1 * w ^ (q - x.2.2)) % (d ^ 2))
      |>.card ≤ ((range q ×ˢ range q).filter
        (fun ω => ∀ p ∈ s, w ^ ω.2 ≡ u ^ ω.1 [MOD p ^ 2])).card * (range q ×ˢ range q).card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun x => (((x.1.1 + (q - x.2.1)) % q, (x.1.2 + (q - x.2.2)) % q), x.2)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range,
        Finset.mem_range] at hx
      obtain ⟨⟨⟨hi, hj⟩, hi', hj'⟩, hF⟩ := hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_range, Finset.mem_product, Finset.mem_range,
        Finset.mem_range]
      refine ⟨⟨⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩, fun p hp => ?_⟩, hi', hj'⟩
      -- hF：u^i·w^{q−j} ≡ u^{i'}·w^{q−j'} (mod d²)，于是 mod p²
      have hp2 : p ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd (hpd p hp) 2
      have h0 : u ^ x.1.1 * w ^ (q - x.1.2) ≡ u ^ x.2.1 * w ^ (q - x.2.2) [MOD p ^ 2] :=
        Nat.ModEq.of_dvd hp2 hF
      have h1 := h0.mul_right (u ^ (q - x.2.1) * w ^ x.1.2)
      have eL : u ^ x.1.1 * w ^ (q - x.1.2) * (u ^ (q - x.2.1) * w ^ x.1.2) =
          u ^ (x.1.1 + (q - x.2.1)) * w ^ q := by
        rw [pow_add, ← Nat.sub_add_cancel hj.le, pow_add, Nat.sub_add_cancel hj.le]
        ring
      have eR : u ^ x.2.1 * w ^ (q - x.2.2) * (u ^ (q - x.2.1) * w ^ x.1.2) =
          u ^ q * w ^ (x.1.2 + (q - x.2.2)) := by
        rw [pow_add, ← Nat.add_sub_of_le hi'.le, pow_add, Nat.add_sub_of_le hi'.le]
        ring
      rw [eL, eR] at h1
      have hL := (hwq p hp).mul_left (u ^ (x.1.1 + (q - x.2.1)))
      rw [mul_one] at hL
      have hR := (huq p hp).mul_right (w ^ (x.1.2 + (q - x.2.2)))
      rw [one_mul] at hR
      have hab : u ^ (x.1.1 + (q - x.2.1)) ≡ w ^ (x.1.2 + (q - x.2.2)) [MOD p ^ 2] :=
        hL.symm.trans (h1.trans hR)
      exact ((pow_modEq_pow_mod (hwq p hp) _).symm.trans hab.symm).trans
        (pow_modEq_pow_mod (huq p hp) _)
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range,
        Finset.mem_range] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hxy
      have e3 : x.2 = y.2 := Prod.ext h3 h4
      rw [h3] at h1
      rw [h4] at h2
      have k1 : x.1.1 % q = y.1.1 % q := Nat.ModEq.add_right_cancel' _ h1
      have k2 : x.1.2 % q = y.1.2 % q := Nat.ModEq.add_right_cancel' _ h2
      rw [Nat.mod_eq_of_lt hx.1.1.1, Nat.mod_eq_of_lt hy.1.1.1] at k1
      rw [Nat.mod_eq_of_lt hx.1.1.2, Nat.mod_eq_of_lt hy.1.1.2] at k2
      exact Prod.ext (Prod.ext k1 k2) e3
  have hcs := card_sq_le_card_image_mul (range q ×ˢ range q)
    (fun ω : ℕ × ℕ => (u ^ ω.1 * w ^ (q - ω.2)) % (d ^ 2))
  have hqq : 0 < q * q := Nat.mul_pos hq hq
  have hmain : q * q * (q * q) ≤
      d * ((range q ×ˢ range q).filter
        (fun ω => ∀ p ∈ s, w ^ ω.2 ≡ u ^ ω.1 [MOD p ^ 2])).card * (q * q) := by
    calc q * q * (q * q) = (range q ×ˢ range q).card ^ 2 := by rw [hΩcard, sq]
      _ ≤ _ := hcs
      _ ≤ d * (((range q ×ˢ range q).filter
            (fun ω => ∀ p ∈ s, w ^ ω.2 ≡ u ^ ω.1 [MOD p ^ 2])).card *
              (range q ×ˢ range q).card) := Nat.mul_le_mul hY hP
      _ = _ := by rw [hΩcard]; ring
  have := Nat.le_of_mul_le_mul_right hmain hqq
  rw [sq]; exact this

/-- **剩余类计数**：Q 中都是 ≥ 5 的素数且 p − 1 ∣ B，s ⊆ Q，M = B·∏Q，则
M² ≤ B²·(∏ s)·|H_s|。 -/
theorem card_resSet {Q s : Finset ℕ} {B : ℕ} (hB0 : 0 < B)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 5 ≤ p ∧ p - 1 ∣ B) (hs : s ⊆ Q) :
    (B * ∏ p ∈ Q, p) ^ 2 ≤ B ^ 2 * (∏ p ∈ s, p) * (resSet s (B * ∏ p ∈ Q, p)).card := by
  have hq0 : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp => (hQ p hp).1.pos
  have hd0 : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hQ p (hs hp)).1.pos
  -- u = 2^B，w = 3^B
  have hu1 : 2 ^ B ≡ 1 [MOD ∏ p ∈ s, p] := by
    have hdvd : ∏ p ∈ s, p ∣ 2 ^ B - 1 := by
      refine Finset.prod_primes_dvd _ (fun p hp => (hQ p (hs hp)).1.prime) fun p hp => ?_
      obtain ⟨hpr, hp5, hpB⟩ := hQ p (hs hp)
      have h := pow_modEq_one_of_prime hpr (coprime_of_prime_ge_five hpr hp5 (Or.inl rfl)) hpB
      exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp h.symm
    exact ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hdvd).symm
  have hw1 : 3 ^ B ≡ 1 [MOD ∏ p ∈ s, p] := by
    have hdvd : ∏ p ∈ s, p ∣ 3 ^ B - 1 := by
      refine Finset.prod_primes_dvd _ (fun p hp => (hQ p (hs hp)).1.prime) fun p hp => ?_
      obtain ⟨hpr, hp5, hpB⟩ := hQ p (hs hp)
      have h := pow_modEq_one_of_prime hpr (coprime_of_prime_ge_five hpr hp5 (Or.inr rfl)) hpB
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp h.symm
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mpr hdvd).symm
  have huq : ∀ p ∈ s, (2 ^ B) ^ (∏ p ∈ Q, p) ≡ 1 [MOD p ^ 2] := by
    intro p hp
    obtain ⟨hpr, hp5, hpB⟩ := hQ p (hs hp)
    rw [← pow_mul]
    exact pow_modEq_one_sq hpr (coprime_of_prime_ge_five hpr hp5 (Or.inl rfl)) hpB
      (Finset.dvd_prod_of_mem _ (hs hp))
  have hwq : ∀ p ∈ s, (3 ^ B) ^ (∏ p ∈ Q, p) ≡ 1 [MOD p ^ 2] := by
    intro p hp
    obtain ⟨hpr, hp5, hpB⟩ := hQ p (hs hp)
    rw [← pow_mul]
    exact pow_modEq_one_sq hpr (coprime_of_prime_ge_five hpr hp5 (Or.inr rfl)) hpB
      (Finset.dvd_prod_of_mem _ (hs hp))
  have hgood := card_good_ge (s := s) hq0 hd0 hu1 hw1 huq hwq
    (fun p hp => Finset.dvd_prod_of_mem _ hp)
  -- (i, j) ↦ (B·j, B·i) 把好点单射到 H_s
  have hinj : ((range (∏ p ∈ Q, p) ×ˢ range (∏ p ∈ Q, p)).filter
      (fun ω => ∀ p ∈ s, (3 ^ B) ^ ω.2 ≡ (2 ^ B) ^ ω.1 [MOD p ^ 2])).card ≤
      (resSet s (B * ∏ p ∈ Q, p)).card := by
    refine Finset.card_le_card_of_injOn (fun ω => (B * ω.2, B * ω.1)) ?_ ?_
    · intro ω hω
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hω
      rw [Finset.mem_coe, resSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range]
      refine ⟨⟨Nat.mul_lt_mul_of_pos_left hω.1.2 hB0, Nat.mul_lt_mul_of_pos_left hω.1.1 hB0⟩,
        fun p hp => ?_⟩
      rw [pow_mul, pow_mul]
      exact hω.2 p hp
    · intro ω₁ _ ω₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hB0 h.2) (Nat.eq_of_mul_eq_mul_left hB0 h.1)
  calc (B * ∏ p ∈ Q, p) ^ 2 = B ^ 2 * (∏ p ∈ Q, p) ^ 2 := by ring
    _ ≤ B ^ 2 * ((∏ p ∈ s, p) * (resSet s (B * ∏ p ∈ Q, p)).card) :=
        Nat.mul_le_mul_left _ (hgood.trans (Nat.mul_le_mul_left _ hinj))
    _ = _ := by ring

/-! ## 第 4 步：G4 区域中周期条件的比例 -/

/-- 一行的下端点 ⌊R·log 3/log 2⌋。 -/
noncomputable def rowLo (R : ℕ) : ℕ := ⌊Real.log 3 / Real.log 2 * R⌋₊

/-- 一行的上端点 ⌊R·(log 16 − log 5)/log 2⌋。 -/
noncomputable def rowHi (R : ℕ) : ℕ := ⌊(Real.log 16 - Real.log 5) / Real.log 2 * R⌋₊

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem alpha_nonneg : 0 ≤ Real.log 3 / Real.log 2 :=
  div_nonneg (Real.log_nonneg (by norm_num)) log_two_pos'.le

theorem beta_nonneg : 0 ≤ (Real.log 16 - Real.log 5) / Real.log 2 := by
  have : Real.log 5 < Real.log 16 := Real.log_lt_log (by norm_num) (by norm_num)
  exact div_nonneg (by linarith) log_two_pos'.le

theorem pow_three_lt_iff (R S : ℕ) : 3 ^ R < 2 ^ S ↔ Real.log 3 / Real.log 2 * R < S := by
  have e : (3 ^ R < 2 ^ S) ↔ ((3 : ℝ) ^ R < (2 : ℝ) ^ S) := by
    constructor <;> intro h <;> exact_mod_cast h
  rw [e, ← Real.log_lt_log_iff (pow_pos (by norm_num : (0 : ℝ) < 3) R)
    (pow_pos (by norm_num : (0 : ℝ) < 2) S), Real.log_pow, Real.log_pow,
    div_mul_eq_mul_div, div_lt_iff₀ log_two_pos']
  constructor <;> intro h <;> linarith

theorem pow_sixteen_iff (R S : ℕ) :
    5 ^ R * 2 ^ S ≤ 16 ^ R ↔ (S : ℝ) ≤ (Real.log 16 - Real.log 5) / Real.log 2 * R := by
  have e : (5 ^ R * 2 ^ S ≤ 16 ^ R) ↔ ((5 : ℝ) ^ R * (2 : ℝ) ^ S ≤ (16 : ℝ) ^ R) := by
    constructor <;> intro h <;> exact_mod_cast h
  rw [e, ← Real.log_le_log_iff (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 5) R)
      (pow_pos (by norm_num : (0 : ℝ) < 2) S)) (pow_pos (by norm_num : (0 : ℝ) < 16) R),
    Real.log_mul (pow_ne_zero R (by norm_num : (5 : ℝ) ≠ 0))
      (pow_ne_zero S (by norm_num : (2 : ℝ) ≠ 0)),
    Real.log_pow, Real.log_pow, Real.log_pow, div_mul_eq_mul_div, le_div_iff₀ log_two_pos']
  constructor <;> intro h <;> linarith

/-- 第 R 行恰好是 (rowLo R, rowHi R]。 -/
theorem mem_row_iff {R S : ℕ} :
    (3 ^ R < 2 ^ S ∧ 5 ^ R * 2 ^ S ≤ 16 ^ R) ↔ S ∈ Ioc (rowLo R) (rowHi R) := by
  have ha : 0 ≤ Real.log 3 / Real.log 2 * R := mul_nonneg alpha_nonneg (Nat.cast_nonneg R)
  have hb : 0 ≤ (Real.log 16 - Real.log 5) / Real.log 2 * R :=
    mul_nonneg beta_nonneg (Nat.cast_nonneg R)
  rw [Finset.mem_Ioc, pow_three_lt_iff, pow_sixteen_iff, rowLo, rowHi, Nat.floor_lt ha,
    Nat.le_floor_iff hb]

theorem le_two_mul_of_row {R S : ℕ} (h : 5 ^ R * 2 ^ S ≤ 16 ^ R) : S ≤ 2 * R := by
  have h1 : 16 ^ R ≤ 5 ^ R * 2 ^ (2 * R) := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, show (16 : ℕ) = 4 * 4 by norm_num, mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) R)
  have h2 : 2 ^ S ≤ 2 ^ (2 * R) :=
    Nat.le_of_mul_le_mul_left (h.trans h1) (Nat.pos_pow_of_pos R (by norm_num))
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-- 区域中满足 P 的坐标数 = 各行中满足 P 的 S 的个数之和。 -/
theorem card_region_filter (T : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((g4Region T).filter P).card =
      ∑ R ∈ range (T + 1), ((Ioc (rowLo R) (rowHi R)).filter (fun S => P (R, S))).card := by
  have hmaps : Set.MapsTo Prod.fst ↑((g4Region T).filter P) ↑(range (T + 1)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, g4Region, Finset.mem_filter,
      Finset.mem_product] at hx
    exact hx.1.1.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hR' : R < T + 1 := Finset.mem_range.mp hR
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun S => (R, S), fun a b h => (Prod.ext_iff.mp h).2⟩
  calc _ = (((Ioc (rowLo R) (rowHi R)).filter (fun S => P (R, S))).map emb).card := by
        congr 1
        ext ⟨R', S⟩
        simp only [Finset.mem_filter, Finset.mem_map, g4Region, Finset.mem_product,
          Finset.mem_range, emb, Function.Embedding.coeFn_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨⟨_, _⟩, hc⟩, hP⟩, rfl⟩
          exact ⟨S, ⟨mem_row_iff.mp hc, hP⟩, rfl, rfl⟩
        · rintro ⟨a, ⟨ha, hP⟩, rfl, rfl⟩
          have hc := mem_row_iff.mpr ha
          have h2 := le_two_mul_of_row hc.2
          exact ⟨⟨⟨⟨hR', by omega⟩, hc⟩, hP⟩, rfl⟩
    _ = _ := Finset.card_map _

/-- N(T) = Σ_R (rowHi R − rowLo R)。 -/
theorem card_region (T : ℕ) :
    (g4Region T).card = ∑ R ∈ range (T + 1), (rowHi R - rowLo R) := by
  have h := card_region_filter T (fun _ => True)
  rw [Finset.filter_true] at h
  rw [h]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.filter_true, Nat.card_Ioc]

/-- 行长 ℓ_R = rowHi R − rowLo R 满足 cR − 1 ≤ ℓ_R ≤ cR + 1，c = log₂(16/15) ∈ (0, 1]。 -/
theorem row_length_bounds : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ R : ℕ,
    c * R - 1 ≤ ((rowHi R - rowLo R : ℕ) : ℝ) ∧ ((rowHi R - rowLo R : ℕ) : ℝ) ≤ c * R + 1 := by
  have h2 := log_two_pos'
  have hl15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hl30 : Real.log 30 = Real.log 2 + Real.log 15 := by
    rw [show (30 : ℝ) = 2 * 15 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h1516 : Real.log 15 < Real.log 16 := Real.log_lt_log (by norm_num) (by norm_num)
  have h1630 : Real.log 16 < Real.log 30 := Real.log_lt_log (by norm_num) (by norm_num)
  have hab : Real.log 3 / Real.log 2 < (Real.log 16 - Real.log 5) / Real.log 2 :=
    div_lt_div_of_pos_right (by linarith) h2
  refine ⟨(Real.log 16 - Real.log 5) / Real.log 2 - Real.log 3 / Real.log 2,
    by linarith, ?_, fun R => ?_⟩
  · rw [div_sub_div_same, div_le_one h2]; linarith
  · have hx : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have ha : 0 ≤ Real.log 3 / Real.log 2 * R := mul_nonneg alpha_nonneg hx
    have hb : 0 ≤ (Real.log 16 - Real.log 5) / Real.log 2 * R := mul_nonneg beta_nonneg hx
    have hle : rowLo R ≤ rowHi R :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hab.le hx)
    rw [Nat.cast_sub hle]
    have f1 := Nat.floor_le ha
    have f2 := Nat.lt_floor_add_one (Real.log 3 / Real.log 2 * R)
    have f3 := Nat.floor_le hb
    have f4 := Nat.lt_floor_add_one ((Real.log 16 - Real.log 5) / Real.log 2 * R)
    simp only [rowLo, rowHi]
    constructor <;> nlinarith

/-- (a, b] 中满足 S mod M ∈ H 的 S 至少 |H|·⌊(b − a)/M⌋ 个（H ⊆ [0, M)）。 -/
theorem card_Ioc_filter_mod_ge {M : ℕ} (hM : 0 < M) (H : Finset ℕ) (hH : H ⊆ range M)
    (a b : ℕ) : H.card * ((b - a) / M) ≤ ((Ioc a b).filter (fun S => S % M ∈ H)).card := by
  rw [← Finset.card_range ((b - a) / M), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun x => a + 1 + (x.1 + M - (a + 1) % M) % M + x.2 * M) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨hβ, hj⟩ := hx
    have hβM : x.1 < M := Finset.mem_range.mp (hH hβ)
    have hr : (a + 1) % M < M := Nat.mod_lt _ hM
    have hc : (x.1 + M - (a + 1) % M) % M < M := Nat.mod_lt _ hM
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : (x.2 + 1) * M ≤ b - a :=
        (Nat.mul_le_mul_right M hj).trans (Nat.div_mul_le_self (b - a) M)
      rw [add_one_mul] at h1
      omega
    · rw [Nat.add_mul_mod_self_right]
      have h1 : a + 1 + (x.1 + M - (a + 1) % M) % M ≡
          (a + 1) % M + (x.1 + M - (a + 1) % M) [MOD M] :=
        Nat.ModEq.add (Nat.mod_modEq (a + 1) M).symm (Nat.mod_modEq _ M)
      have h2 : (a + 1) % M + (x.1 + M - (a + 1) % M) = x.1 + M := by omega
      rw [h2] at h1
      have h3 : (a + 1 + (x.1 + M - (a + 1) % M) % M) % M = x.1 := by
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hβM]
      rw [h3]; exact hβ
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
    have hxM : x.1 < M := Finset.mem_range.mp (hH hx.1)
    have hyM : y.1 < M := Finset.mem_range.mp (hH hy.1)
    simp only at hxy
    -- 先比较 mod M 的余数
    have hmod : ∀ z : ℕ × ℕ, z.1 < M →
        (a + 1 + (z.1 + M - (a + 1) % M) % M + z.2 * M) % M = z.1 := by
      intro z hz
      rw [Nat.add_mul_mod_self_right]
      have h1 : a + 1 + (z.1 + M - (a + 1) % M) % M ≡
          (a + 1) % M + (z.1 + M - (a + 1) % M) [MOD M] :=
        Nat.ModEq.add (Nat.mod_modEq (a + 1) M).symm (Nat.mod_modEq _ M)
      have hr : (a + 1) % M < M := Nat.mod_lt _ hM
      have h2 : (a + 1) % M + (z.1 + M - (a + 1) % M) = z.1 + M := by omega
      rw [h2] at h1
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
    have e1 : x.1 = y.1 := by
      rw [← hmod x hxM, ← hmod y hyM, hxy]
    rw [e1] at hxy
    have e2 : x.2 * M = y.2 * M := by omega
    exact Prod.ext e1 (Nat.eq_of_mul_eq_mul_right hM e2)

/-- ⌊n/M⌋ ≥ n/M − 1。 -/
theorem natDiv_ge (n M : ℕ) (hM : 0 < M) : (n : ℝ) / M - 1 ≤ ((n / M : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := n) hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h' : (n : ℝ) < ((n / M : ℕ) : ℝ) * M + M := by exact_mod_cast h
  rw [div_sub_one hM'.ne', div_le_iff₀ hM']
  linarith

/-- 对齐块求和：M·(Σ_{r<M} h r)·K(K − 1) ≤ 2·Σ_{R < KM} h(R mod M)·R。 -/
theorem block_sum (M : ℕ) (h : ℕ → ℝ) (hh : ∀ r, 0 ≤ h r) (K : ℕ) :
    (M : ℝ) * (∑ r ∈ range M, h r) * K * (K - 1) ≤
      2 * ∑ R ∈ range (K * M), h (R % M) * (R : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [add_one_mul, Finset.sum_range_add]
    have hblock : (K : ℝ) * M * ∑ r ∈ range M, h r ≤
        ∑ r ∈ range M, h ((K * M + r) % M) * ((K * M + r : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      push_cast
      nlinarith [hh r, mul_nonneg (hh r) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast
    nlinarith [hblock, ih]

/-- **区域计数**：存在 T₀（只依赖 M），使对任意 H ⊆ [0, M)² 与 T ≥ T₀，
|H|·N(T) ≤ 4M²·#{(R, S) ∈ 区域 : (R mod M, S mod M) ∈ H}。 -/
theorem region_count (M : ℕ) (hM : 0 < M) : ∃ T₀ : ℕ, ∀ H : Finset (ℕ × ℕ),
    H ⊆ range M ×ˢ range M → ∀ T, T₀ ≤ T →
      H.card * (g4Region T).card ≤
        4 * M ^ 2 * ((g4Region T).filter (fun x => (x.1 % M, x.2 % M) ∈ H)).card := by
  obtain ⟨c, hc0, hc1, hrow⟩ := row_length_bounds
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨2 * M + ⌈(16 * (M : ℝ) ^ 3 + 8 * M + 3) / c⌉₊ + 1, fun H hH T hT => ?_⟩
  rcases Nat.eq_zero_or_pos H.card with hH0 | hH0
  · rw [hH0, zero_mul]; exact Nat.zero_le _
  -- 每个 r 的纤维 H_r
  set hr : ℕ → ℕ := fun r => (H.filter (fun x => x.1 = r)).card with hr_def
  have hr_le : ∀ r, hr r ≤ M := by
    intro r
    calc hr r ≤ (range M).card := by
          refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter] at hx
            rw [Finset.mem_coe]
            exact (Finset.mem_product.mp (hH hx.1)).2
          · intro x hx y hy hxy
            rw [Finset.mem_coe, Finset.mem_filter] at hx hy
            exact Prod.ext (hx.2.trans hy.2.symm) hxy
      _ = M := Finset.card_range M
  have hr_sum : ∑ r ∈ range M, hr r = H.card := by
    have hmaps : Set.MapsTo Prod.fst ↑H ↑(range M) := by
      intro x hx
      rw [Finset.mem_coe] at hx
      rw [Finset.mem_coe]
      exact (Finset.mem_product.mp (hH hx)).1
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  -- 每一行的下界
  have hrowcount : ∀ R, hr (R % M) * ((rowHi R - rowLo R) / M) ≤
      ((Ioc (rowLo R) (rowHi R)).filter
        (fun S => ((R, S).1 % M, (R, S).2 % M) ∈ H)).card := by
    intro R
    set H' := (H.filter (fun x => x.1 = R % M)).image Prod.snd
    have hH' : H' ⊆ range M := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_product.mp (hH (Finset.mem_filter.mp hx).1)).2
    have hcard : H'.card = hr (R % M) := by
      refine Finset.card_image_of_injOn ?_
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
    have hfil : (Ioc (rowLo R) (rowHi R)).filter (fun S => ((R, S).1 % M, (R, S).2 % M) ∈ H) =
        (Ioc (rowLo R) (rowHi R)).filter (fun S => S % M ∈ H') := by
      refine Finset.filter_congr fun S _ => ?_
      constructor
      · intro h
        exact Finset.mem_image.mpr ⟨(R % M, S % M), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
      · intro h
        obtain ⟨⟨a, b⟩, hab, hb⟩ := Finset.mem_image.mp h
        rw [Finset.mem_filter] at hab
        simp only at hab hb
        rw [← hab.2, ← hb]
        exact hab.1
    rw [hfil, ← hcard]
    exact card_Ioc_filter_mod_ge hM H' hH' _ _
  -- 计数的实数下界
  set cnt := ((g4Region T).filter (fun x => (x.1 % M, x.2 % M) ∈ H)).card with hcnt
  set K := T / M with hK
  have hKM : K * M ≤ T := Nat.div_mul_le_self T M
  have hcount1 : (∑ R ∈ range (T + 1), ((hr (R % M) : ℝ) *
      (((rowHi R - rowLo R : ℕ) : ℝ) / M - 1))) ≤ cnt := by
    rw [hcnt, card_region_filter]
    push_cast
    refine Finset.sum_le_sum fun R _ => ?_
    have h1 := hrowcount R
    have h2 : (hr (R % M) : ℝ) * (((rowHi R - rowLo R : ℕ) : ℝ) / M - 1) ≤
        (hr (R % M) : ℝ) * (((rowHi R - rowLo R) / M : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (natDiv_ge _ M hM) (Nat.cast_nonneg _)
    have h3 : ((hr (R % M) * ((rowHi R - rowLo R) / M) : ℕ) : ℝ) ≤
        (((Ioc (rowLo R) (rowHi R)).filter
          (fun S => ((R, S).1 % M, (R, S).2 % M) ∈ H)).card : ℝ) := by
      exact_mod_cast h1
    push_cast at h3
    linarith
  have hsumR : ∑ R ∈ range (T + 1), (hr (R % M) : ℝ) * (R : ℝ) ≥
      (M : ℝ) * H.card * K * (K - 1) / 2 := by
    have hb := block_sum M (fun r => (hr r : ℝ)) (fun r => Nat.cast_nonneg _) K
    have hsub : ∑ R ∈ range (K * M), (hr (R % M) : ℝ) * (R : ℝ) ≤
        ∑ R ∈ range (T + 1), (hr (R % M) : ℝ) * (R : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun R _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hHs : (∑ r ∈ range M, (hr r : ℝ)) = H.card := by exact_mod_cast hr_sum
    rw [hHs] at hb
    linarith
  have hsumH : ∑ R ∈ range (T + 1), (hr (R % M) : ℝ) ≤ (T + 1) * M := by
    calc ∑ R ∈ range (T + 1), (hr (R % M) : ℝ) ≤ ∑ R ∈ range (T + 1), (M : ℝ) :=
          Finset.sum_le_sum fun R _ => by exact_mod_cast hr_le (R % M)
      _ = (T + 1) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hcount2 : (c * H.card * K * (K - 1)) / 2 - (M + 1) * (T + 1) ≤ (cnt : ℝ) := by
    have hterm : ∀ R ∈ range (T + 1), (hr (R % M) : ℝ) * (c / M * R - (1 / M + 1)) ≤
        (hr (R % M) : ℝ) * (((rowHi R - rowLo R : ℕ) : ℝ) / M - 1) := by
      intro R _
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := (hrow R).1
      have hM' : (0 : ℝ) < M := by linarith
      rw [show c / M * R - (1 / M + 1) = (c * R - 1) / M - 1 by field_simp; ring]
      exact sub_le_sub_right (div_le_div_of_nonneg_right this hM'.le) 1
    have hs := Finset.sum_le_sum hterm
    have hexp : ∑ R ∈ range (T + 1), (hr (R % M) : ℝ) * (c / M * R - (1 / M + 1)) =
        c / M * ∑ R ∈ range (T + 1), (hr (R % M) : ℝ) * (R : ℝ) -
          (1 / M + 1) * ∑ R ∈ range (T + 1), (hr (R % M) : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun R _ => ?_
      ring
    rw [hexp] at hs
    have hcM : 0 ≤ c / M := div_nonneg hc0.le (by linarith)
    have e1 : c / M * ((M : ℝ) * H.card * K * (K - 1) / 2) = c * H.card * K * (K - 1) / 2 := by
      field_simp
    have e2 := mul_le_mul_of_nonneg_left hsumR hcM
    rw [e1] at e2
    have e3 : (1 / M + 1) * ∑ R ∈ range (T + 1), (hr (R % M) : ℝ) ≤ (M + 1) * (T + 1) := by
      have h1 : (0 : ℝ) ≤ 1 / M + 1 := by positivity
      calc (1 / M + 1) * ∑ R ∈ range (T + 1), (hr (R % M) : ℝ)
          ≤ (1 / M + 1) * ((T + 1) * M) := mul_le_mul_of_nonneg_left hsumH h1
        _ = (M + 1) * (T + 1) := by field_simp; ring
    linarith
  -- N(T) 的上界
  have hN : ((g4Region T).card : ℝ) ≤ (T + 1) * (c * T + 1) := by
    rw [card_region]
    push_cast
    calc ∑ R ∈ range (T + 1), ((rowHi R - rowLo R : ℕ) : ℝ)
        ≤ ∑ R ∈ range (T + 1), (c * T + 1) := by
          refine Finset.sum_le_sum fun R hR => ?_
          have hRT : (R : ℝ) ≤ T := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
          have := (hrow R).2
          nlinarith
      _ = (T + 1) * (c * T + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  -- 最后的不等式
  have hTr : (2 * M : ℝ) + (16 * M ^ 3 + 8 * M + 3) / c + 1 ≤ T := by
    have h1 := Nat.le_ceil ((16 * (M : ℝ) ^ 3 + 8 * M + 3) / c)
    have h2 : ((2 * M + ⌈(16 * (M : ℝ) ^ 3 + 8 * M + 3) / c⌉₊ + 1 : ℕ) : ℝ) ≤ T := by
      exact_mod_cast hT
    push_cast at h2
    linarith
  have hcT : 16 * (M : ℝ) ^ 3 + 8 * M + 3 ≤ c * T := by
    have h1 : (16 * (M : ℝ) ^ 3 + 8 * M + 3) / c ≤ T := by linarith
    rwa [div_le_iff₀ hc0, mul_comm] at h1
  have hT2M : (2 * M : ℝ) ≤ T := by
    have : 0 ≤ (16 * (M : ℝ) ^ 3 + 8 * M + 3) / c := by positivity
    linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  -- K ≥ T/M − 1
  have hKr : (T : ℝ) < (K + 1) * M := by
    have := Nat.lt_div_mul_add (a := T) hM
    have h' : (T : ℝ) < (K : ℝ) * M + M := by exact_mod_cast this
    linarith
  have hMK : (T : ℝ) - M ≤ M * K := by nlinarith
  have hMK1 : (T : ℝ) - 2 * M ≤ M * (K - 1) := by nlinarith
  have hA : (1 : ℝ) ≤ H.card := by exact_mod_cast hH0
  have hA0 : (0 : ℝ) ≤ H.card := by linarith
  have hsq : ((T : ℝ) - 2 * M) ^ 2 ≤ (M : ℝ) ^ 2 * (K * (K - 1)) := by
    have e1 : 0 ≤ (T : ℝ) - 2 * M := by linarith
    have e2 : (T : ℝ) - 2 * M ≤ T - M := by linarith
    calc ((T : ℝ) - 2 * M) ^ 2 = (T - 2 * M) * (T - 2 * M) := sq _
      _ ≤ (M * K) * (M * (K - 1)) := mul_le_mul (e2.trans hMK) hMK1 e1 (by linarith)
      _ = (M : ℝ) ^ 2 * (K * (K - 1)) := by ring
  -- 4M²·cnt ≥ 2c|H|(T − 2M)² − 4M²(M+1)(T+1)
  have hlow : 2 * c * H.card * ((T : ℝ) - 2 * M) ^ 2 - 4 * M ^ 2 * (M + 1) * (T + 1) ≤
      4 * (M : ℝ) ^ 2 * cnt := by
    have e1 : 2 * c * H.card * ((T : ℝ) - 2 * M) ^ 2 ≤
        2 * c * H.card * ((M : ℝ) ^ 2 * (K * (K - 1))) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have e2 : (0 : ℝ) ≤ 4 * M ^ 2 := by positivity
    have e3 := mul_le_mul_of_nonneg_left hcount2 e2
    nlinarith
  have hgoal : (H.card : ℝ) * (g4Region T).card ≤ 4 * (M : ℝ) ^ 2 * cnt := by
    have e1 : (H.card : ℝ) * (g4Region T).card ≤ H.card * ((T + 1) * (c * T + 1)) :=
      mul_le_mul_of_nonneg_left hN hA0
    -- |H|(T+1)(cT+1) ≤ |H|(cT² + 3T)
    have e2 : (H.card : ℝ) * ((T + 1) * (c * T + 1)) ≤ H.card * (c * T ^ 2 + 3 * T) := by
      refine mul_le_mul_of_nonneg_left ?_ hA0
      nlinarith
    -- 2c|H|(T−2M)² − 4M²(M+1)(T+1) ≥ |H|(cT² + 3T)
    have e3 : (H.card : ℝ) * (c * T ^ 2 + 3 * T) ≤
        2 * c * H.card * ((T : ℝ) - 2 * M) ^ 2 - 4 * M ^ 2 * (M + 1) * (T + 1) := by
      have k1 : (M : ℝ) ^ 2 * (M + 1) ≤ 2 * M ^ 3 := by nlinarith
      have k2 : 4 * (M : ℝ) ^ 2 * (M + 1) * (T + 1) ≤ 16 * M ^ 3 * T := by nlinarith
      have k3 : (H.card : ℝ) * (8 * c * M * T) ≤ H.card * (8 * M * T) := by
        refine mul_le_mul_of_nonneg_left ?_ hA0
        have : c * (8 * M * T) ≤ 1 * (8 * M * T) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
        linarith
      have k4 : (16 * (M : ℝ) ^ 3 + 8 * M + 3) * T ≤ c * T * T :=
        mul_le_mul_of_nonneg_right hcT (by linarith)
      have k5 : (16 * (M : ℝ) ^ 3) * T ≤ H.card * (16 * M ^ 3 * T) := by
        have : (0 : ℝ) ≤ 16 * M ^ 3 * T := by positivity
        nlinarith
      have k6 : (H.card : ℝ) * ((16 * (M : ℝ) ^ 3 + 8 * M + 3) * T) ≤
          H.card * (c * T * T) := mul_le_mul_of_nonneg_left k4 hA0
      nlinarith
    linarith
  exact_mod_cast hgoal

/-! ## 第 5 步：解析部分 -/

/-- 0 ≤ a ≤ 1 ⇒ e^{a/2} ≤ 1 + a。 -/
theorem exp_half_le_one_add {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : Real.exp (a / 2) ≤ 1 + a := by
  have hpos : 0 < 1 + a := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have h : 1 / (1 + a) ≤ 1 - a / 2 := by
    rw [div_le_iff₀ hpos]; nlinarith
  rw [one_div] at h
  calc Real.exp (a / 2) ≤ Real.exp (Real.log (1 + a)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 + a := Real.exp_log hpos

/-- 光滑数整除阶乘的幂：n 的素因子都 ≤ y、log₂ n ≤ K ⇒ n ∣ (y!)^K。 -/
theorem dvd_factorial_pow_of_smooth {n y K : ℕ} (hn : n ≠ 0)
    (hsm : ∀ q ∈ n.primeFactors, q ≤ y) (hK : Nat.log 2 n ≤ K) : n ∣ (y !) ^ K := by
  rw [← Nat.factorization_le_iff_dvd hn (pow_ne_zero _ (Nat.factorial_ne_zero y)),
    Finsupp.le_iff]
  intro q hq
  rw [Nat.support_factorization] at hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hv : n.factorization q ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le one_lt_two
    calc 2 ^ n.factorization q ≤ q ^ n.factorization q :=
          Nat.pow_le_pow_left hqp.two_le _
      _ ≤ n := Nat.ordProj_le q hn
  have hf : 1 ≤ (y !).factorization q :=
    (hqp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero y)).mp
      (Nat.dvd_factorial hqp.pos (hsm q hq))
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  calc n.factorization q ≤ K := hv.trans hK
    _ = K * 1 := (mul_one K).symm
    _ ≤ K * (y !).factorization q := Nat.mul_le_mul_left K hf

/-- x ≥ A^{1/s} ⇒ x^s ≥ A（A ≥ 0，s > 0）。 -/
theorem rpow_ge_of_ge_root {A s x : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (hx : A ^ s⁻¹ ≤ x) :
    A ≤ x ^ s := by
  calc A = (A ^ s⁻¹) ^ s := (Real.rpow_inv_rpow hA hs.ne').symm
    _ ≤ x ^ s := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hx hs.le

/-- **解析部分**：存在 ≥ 5 的素数集 Q 与 B > 0（p − 1 ∣ B），使 L·B² ≤ ∏_{p ∈ Q} (1 + (p^t − 1)/p)。 -/
theorem exists_Q_of_SSP {δ σ t : ℝ} (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (ht : δ + σ < t) (ht1 : t ≤ 1)
    (h : SmoothShiftedPrimes δ σ) (L : ℝ) :
    ∃ Q : Finset ℕ, ∃ B : ℕ, 0 < B ∧ (∀ p ∈ Q, p.Prime ∧ 5 ≤ p ∧ p - 1 ∣ B) ∧
      L * (B : ℝ) ^ 2 ≤ ∏ p ∈ Q, (1 + ((p : ℝ) ^ t - 1) / p) := by
  have ht0 : 0 < t := by linarith
  set ε := (t - σ - δ) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  have hδ1 : δ ≤ 1 := by linarith
  set A := 20 * (100 / ε ^ 2 + |L|) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨x, hxX, hcount⟩ := h (⌈A ^ (2 * ε)⁻¹⌉₊ + ⌈(2 : ℝ) ^ t⁻¹⌉₊ + 2)
  set Q := (Ioc (2 * x) (5 * x)).filter
    (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ ⌊(x : ℝ) ^ δ⌋₊) with hQ
  set y := ⌊(x : ℝ) ^ δ⌋₊ with hy
  set K := Nat.log 2 (5 * x) with hK
  -- x 的大小
  have hxr : (⌈A ^ (2 * ε)⁻¹⌉₊ + ⌈(2 : ℝ) ^ t⁻¹⌉₊ + 2 : ℝ) ≤ x := by exact_mod_cast hxX
  have hx2 : (2 : ℝ) ≤ x := by
    have := Nat.cast_nonneg (α := ℝ) ⌈A ^ (2 * ε)⁻¹⌉₊
    have := Nat.cast_nonneg (α := ℝ) ⌈(2 : ℝ) ^ t⁻¹⌉₊
    linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxA : A ^ (2 * ε)⁻¹ ≤ x := by
    have := Nat.le_ceil (A ^ (2 * ε)⁻¹)
    have := Nat.cast_nonneg (α := ℝ) ⌈(2 : ℝ) ^ t⁻¹⌉₊
    linarith
  have hx2t : (2 : ℝ) ^ t⁻¹ ≤ x := by
    have := Nat.le_ceil ((2 : ℝ) ^ t⁻¹)
    have := Nat.cast_nonneg (α := ℝ) ⌈A ^ (2 * ε)⁻¹⌉₊
    linarith
  have hz : A ≤ (x : ℝ) ^ (2 * ε) := rpow_ge_of_ge_root hA0 (by linarith) hxA
  have hxt : (2 : ℝ) ≤ (x : ℝ) ^ t := rpow_ge_of_ge_root (by norm_num) ht0 hx2t
  have hxn : 2 ≤ x := by exact_mod_cast hx2
  refine ⟨Q, (y !) ^ K, pow_pos (Nat.factorial_pos y) K, ?_, ?_⟩
  · -- Q 的元素
    intro p hp
    rw [hQ, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hp1, hp2⟩, hpr, hsm⟩ := hp
    refine ⟨hpr, by omega, ?_⟩
    refine dvd_factorial_pow_of_smooth (by omega) hsm ?_
    exact Nat.log_mono_right (by omega)
  · -- 主不等式
    have h5x : (0 : ℝ) < 5 * x := by linarith
    -- (1) 每个因子 ≥ exp(x^{t−1}/20)
    have hfac : ∀ p ∈ Q, Real.exp ((x : ℝ) ^ (t - 1) / 20) ≤ 1 + ((p : ℝ) ^ t - 1) / p := by
      intro p hp
      rw [hQ, Finset.mem_filter, Finset.mem_Ioc] at hp
      obtain ⟨⟨hp1, hp2⟩, hpr, _⟩ := hp
      have hpx : (x : ℝ) ≤ p := by
        have : (2 * x : ℝ) < p := by exact_mod_cast hp1
        linarith
      have hp5 : (p : ℝ) ≤ 5 * x := by exact_mod_cast hp2
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1' : (1 : ℝ) ≤ p := by linarith
      have hpt : (2 : ℝ) ≤ (p : ℝ) ^ t := hxt.trans (Real.rpow_le_rpow hx0.le hpx ht0.le)
      have hpt1 : (p : ℝ) ^ t ≤ p := by
        calc (p : ℝ) ^ t ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1' ht1
          _ = p := Real.rpow_one _
      set a := ((p : ℝ) ^ t - 1) / p with ha
      have ha0 : 0 ≤ a := div_nonneg (by linarith) hp0.le
      have ha1 : a ≤ 1 := by rw [ha, div_le_one hp0]; linarith
      -- a ≥ p^{t−1}/2 ≥ (5x)^{t−1}/2 ≥ x^{t−1}/10
      have hpow : (p : ℝ) ^ (t - 1) = (p : ℝ) ^ t / p := Real.rpow_sub_one hp0.ne' t
      have ha2 : (p : ℝ) ^ (t - 1) / 2 ≤ a := by
        rw [ha, hpow, div_div, div_le_div_iff₀ (by positivity) hp0]
        nlinarith
      have h5 : (5 * (x : ℝ)) ^ (t - 1) ≤ (p : ℝ) ^ (t - 1) :=
        Real.rpow_le_rpow_of_nonpos hp0 hp5 (by linarith)
      have h55 : (5 * (x : ℝ)) ^ (t - 1) = (5 : ℝ) ^ (t - 1) * (x : ℝ) ^ (t - 1) :=
        Real.mul_rpow (by norm_num) hx0.le
      have h5' : (1 : ℝ) / 5 ≤ (5 : ℝ) ^ (t - 1) := by
        calc (1 : ℝ) / 5 = (5 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
          _ ≤ (5 : ℝ) ^ (t - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hxpos : 0 ≤ (x : ℝ) ^ (t - 1) := Real.rpow_nonneg hx0.le _
      have hax : (x : ℝ) ^ (t - 1) / 10 ≤ a := by nlinarith
      calc Real.exp ((x : ℝ) ^ (t - 1) / 20) ≤ Real.exp (a / 2) := by
            rw [Real.exp_le_exp]; linarith
        _ ≤ 1 + a := exp_half_le_one_add ha0 ha1
    have hprod : Real.exp ((x : ℝ) ^ (t - 1) / 20) ^ Q.card ≤
        ∏ p ∈ Q, (1 + ((p : ℝ) ^ t - 1) / p) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) hfac
    rw [← Real.exp_nsmul, nsmul_eq_mul] at hprod
    -- (2) 指数 ≥ x^{t−σ}/20
    have hE1 : (x : ℝ) ^ (t - σ) / 20 ≤ (Q.card : ℝ) * ((x : ℝ) ^ (t - 1) / 20) := by
      have e : (x : ℝ) ^ (t - σ) = (x : ℝ) ^ (1 - σ) * (x : ℝ) ^ (t - 1) := by
        rw [← Real.rpow_add hx0]; ring_nf
      rw [e]
      have : 0 ≤ (x : ℝ) ^ (t - 1) := Real.rpow_nonneg hx0.le _
      nlinarith [hcount]
    -- (3) B ≤ (5x)^{yK}，B² ≤ exp(2yK·log 5x)
    have hy5 : y ≤ 5 * x := by
      have h1 : (x : ℝ) ^ δ ≤ x := by
        calc (x : ℝ) ^ δ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hδ1
          _ = x := Real.rpow_one _
      have h2 : (y : ℝ) ≤ (x : ℝ) ^ δ := Nat.floor_le (Real.rpow_nonneg hx0.le _)
      have : (y : ℝ) ≤ 5 * x := by linarith
      exact_mod_cast this
    have hBn : (y !) ^ K ≤ (5 * x) ^ (y * K) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left ((Nat.factorial_le_pow y).trans (Nat.pow_le_pow_left hy5 y)) K
    have hB : (((y !) ^ K : ℕ) : ℝ) ≤ Real.exp ((y * K : ℕ) * Real.log (5 * x)) := by
      have h1 : (((y !) ^ K : ℕ) : ℝ) ≤ (((5 * x) ^ (y * K) : ℕ) : ℝ) := by exact_mod_cast hBn
      have h2 : (((5 * x) ^ (y * K) : ℕ) : ℝ) = Real.exp ((y * K : ℕ) * Real.log (5 * x)) := by
        rw [← Real.exp_nsmul, nsmul_eq_mul.symm, Real.exp_nsmul, Real.exp_log h5x]
        push_cast; ring
      linarith
    have hB0 : (0 : ℝ) ≤ (((y !) ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB2 : (((y !) ^ K : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * ((y * K : ℕ) * Real.log (5 * x))) := by
      rw [show 2 * ((y * K : ℕ) * Real.log (5 * x)) =
          (y * K : ℕ) * Real.log (5 * x) + (y * K : ℕ) * Real.log (5 * x) by ring,
        Real.exp_add, sq]
      exact mul_le_mul hB hB hB0 (Real.exp_pos _).le
    -- (4) 2yK·log 5x ≤ 100 x^{δ+2ε}/ε²
    have hlog5 : 0 ≤ Real.log (5 * x) := Real.log_nonneg (by linarith)
    have hKr : (K : ℝ) * Real.log 2 ≤ Real.log (5 * x) := by
      have h1 : 2 ^ K ≤ 5 * x := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 : ℝ)) ^ K ≤ 5 * x := by exact_mod_cast h1
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    have hK2 : (K : ℝ) ≤ 2 * Real.log (5 * x) := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
    have hyr : (y : ℝ) ≤ (x : ℝ) ^ δ := Nat.floor_le (Real.rpow_nonneg hx0.le _)
    have hlogε : Real.log (5 * x) ≤ 5 * (x : ℝ) ^ ε / ε := by
      have h1 := Real.log_le_rpow_div h5x.le hε0
      have h2 : (5 * (x : ℝ)) ^ ε = (5 : ℝ) ^ ε * (x : ℝ) ^ ε := Real.mul_rpow (by norm_num) hx0.le
      have h3 : (5 : ℝ) ^ ε ≤ 5 := by
        calc (5 : ℝ) ^ ε ≤ (5 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
          _ = 5 := Real.rpow_one _
      have h4 : 0 ≤ (x : ℝ) ^ ε := Real.rpow_nonneg hx0.le _
      rw [h2] at h1
      calc Real.log (5 * x) ≤ (5 : ℝ) ^ ε * (x : ℝ) ^ ε / ε := h1
        _ ≤ 5 * (x : ℝ) ^ ε / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 h4) hε0.le
    set w := (x : ℝ) ^ (δ + 2 * ε) with hw
    set z := (x : ℝ) ^ (2 * ε) with hzdef
    have hw1 : 1 ≤ w := Real.one_le_rpow hx1 (by linarith)
    have hxεsq : ((x : ℝ) ^ ε) ^ 2 = z := by
      rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; ring_nf
    have hwz : (x : ℝ) ^ (t - σ) = w * z := by
      rw [hw, hzdef, ← Real.rpow_add hx0]; congr 1; rw [hε]; ring
    have hE2 : 2 * ((y * K : ℕ) * Real.log (5 * x)) ≤ 100 * w / ε ^ 2 := by
      push_cast
      have hlogsq : Real.log (5 * x) ^ 2 ≤ 25 * z / ε ^ 2 := by
        have h0 : 0 ≤ 5 * (x : ℝ) ^ ε / ε := le_trans hlog5 hlogε
        calc Real.log (5 * x) ^ 2 ≤ (5 * (x : ℝ) ^ ε / ε) ^ 2 := pow_le_pow_left₀ hlog5 hlogε 2
          _ = 25 * ((x : ℝ) ^ ε) ^ 2 / ε ^ 2 := by ring
          _ = 25 * z / ε ^ 2 := by rw [hxεsq]
      have hxδ : (x : ℝ) ^ δ * z = w := by
        rw [hw, hzdef, ← Real.rpow_add hx0]
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      calc 2 * ((y : ℝ) * K * Real.log (5 * x))
          ≤ 2 * ((x : ℝ) ^ δ * (2 * Real.log (5 * x)) * Real.log (5 * x)) := by
            have := mul_le_mul hyr hK2 hK0 (Real.rpow_nonneg hx0.le _)
            nlinarith
        _ = 4 * (x : ℝ) ^ δ * Real.log (5 * x) ^ 2 := by ring
        _ ≤ 4 * (x : ℝ) ^ δ * (25 * z / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hlogsq (by positivity)
        _ = 100 * ((x : ℝ) ^ δ * z) / ε ^ 2 := by ring
        _ = 100 * w / ε ^ 2 := by rw [hxδ]
    -- (5) |L| + 100w/ε² ≤ wz/20
    have hfinal : |L| + 100 * w / ε ^ 2 ≤ w * z / 20 := by
      have h1 : 20 * (100 / ε ^ 2 + |L|) ≤ z := by rw [← hA]; exact hz
      have h2 : 0 ≤ 100 / ε ^ 2 + |L| := by positivity
      have h3 : w * (100 / ε ^ 2 + |L|) ≤ w * z / 20 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
        nlinarith
      have h4 : |L| ≤ w * |L| := by nlinarith [abs_nonneg L]
      have h5 : 100 * w / ε ^ 2 = w * (100 / ε ^ 2) := by ring
      nlinarith
    -- 合并
    have hLexp : L ≤ Real.exp |L| := by
      have := Real.add_one_le_exp |L|
      have := le_abs_self L
      linarith
    calc L * (((y !) ^ K : ℕ) : ℝ) ^ 2
        ≤ Real.exp |L| * Real.exp (2 * ((y * K : ℕ) * Real.log (5 * x))) := by
          have hsq0 : 0 ≤ (((y !) ^ K : ℕ) : ℝ) ^ 2 := sq_nonneg _
          calc L * (((y !) ^ K : ℕ) : ℝ) ^ 2 ≤ Real.exp |L| * (((y !) ^ K : ℕ) : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hLexp hsq0
            _ ≤ _ := mul_le_mul_of_nonneg_left hB2 (Real.exp_pos _).le
      _ = Real.exp (|L| + 2 * ((y * K : ℕ) * Real.log (5 * x))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((Q.card : ℝ) * ((x : ℝ) ^ (t - 1) / 20)) := by
          rw [Real.exp_le_exp]
          rw [hwz] at hE1
          linarith
      _ ≤ _ := hprod

/-! ## 第 6 步：合起来 -/

theorem region_nonempty {T : ℕ} (hT : 3 ≤ T) : 0 < (g4Region T).card := by
  refine Finset.card_pos.mpr ⟨(3, 5), ?_⟩
  rw [g4Region, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by omega, by omega⟩, by norm_num, by norm_num⟩

/-- **G4.1（以光滑移位素数为假设）**：0 ≤ δ、0 ≤ σ、δ + σ < t ≤ 1 ⇒ Z_t(T) → ∞。 -/
theorem tendsto_Zt_of_SSP {δ σ t : ℝ} (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (ht : δ + σ < t)
    (ht1 : t ≤ 1) (h : SmoothShiftedPrimes δ σ) :
    Filter.Tendsto (Zt t) Filter.atTop Filter.atTop := by
  have ht0 : 0 < t := by linarith
  rw [Filter.tendsto_atTop]
  intro X
  obtain ⟨Q, B, hB0, hQ, hW⟩ := exists_Q_of_SSP hδ hσ ht ht1 h (4 * X)
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  have hq0 : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp => (hQ p hp).1.pos
  have hM0 : 0 < B * ∏ p ∈ Q, p := Nat.mul_pos hB0 hq0
  obtain ⟨T₀, hT₀⟩ := region_count (B * ∏ p ∈ Q, p) hM0
  rw [Filter.eventually_atTop]
  refine ⟨max T₀ 3, fun T hT => ?_⟩
  have hTT₀ : T₀ ≤ T := le_of_max_le_left hT
  have hT3 : 3 ≤ T := le_of_max_le_right hT
  have hN := region_nonempty hT3
  have hNr : (0 : ℝ) < (g4Region T).card := by exact_mod_cast hN
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  -- 每个 s ⊆ Q：N ≤ 4B²·d_s·cnt_s
  have hper : ∀ s ∈ Q.powerset,
      ((g4Region T).card : ℝ) / (4 * B ^ 2) * ∏ p ∈ s, (((p : ℝ) ^ t - 1) / p) ≤
        (∏ p ∈ s, ((p : ℝ) ^ t - 1)) *
          (((g4Region T).filter (fun x => ∀ p ∈ s, p ^ 2 ∣ 2 ^ x.2 - 3 ^ x.1)).card : ℝ) := by
    intro s hs
    have hsQ : s ⊆ Q := Finset.mem_powerset.mp hs
    have hd0 : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hQ p (hsQ hp)).1.pos
    -- 条件化为剩余类
    have hcong : (g4Region T).filter (fun x => ∀ p ∈ s, p ^ 2 ∣ 2 ^ x.2 - 3 ^ x.1) =
        (g4Region T).filter (fun x => (x.1 % (B * ∏ p ∈ Q, p), x.2 % (B * ∏ p ∈ Q, p)) ∈
          resSet s (B * ∏ p ∈ Q, p)) := by
      refine Finset.filter_congr fun x hx => ?_
      rw [g4Region, Finset.mem_filter] at hx
      have hlt : 3 ^ x.1 ≤ 2 ^ x.2 := hx.2.1.le
      rw [resSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hiff : ∀ p ∈ s, (p ^ 2 ∣ 2 ^ x.2 - 3 ^ x.1 ↔
          3 ^ (x.1 % (B * ∏ p ∈ Q, p)) ≡ 2 ^ (x.2 % (B * ∏ p ∈ Q, p)) [MOD p ^ 2]) := by
        intro p hp
        obtain ⟨hpr, hp5, hpB⟩ := hQ p (hsQ hp)
        have h3 := pow_modEq_one_sq hpr (coprime_of_prime_ge_five hpr hp5 (Or.inr rfl)) hpB
          (Finset.dvd_prod_of_mem (fun p => p) (hsQ hp))
        have h2 := pow_modEq_one_sq hpr (coprime_of_prime_ge_five hpr hp5 (Or.inl rfl)) hpB
          (Finset.dvd_prod_of_mem (fun p => p) (hsQ hp))
        rw [← Nat.modEq_iff_dvd' hlt]
        constructor
        · intro h
          exact ((pow_modEq_pow_mod h3 x.1).symm.trans h).trans (pow_modEq_pow_mod h2 x.2)
        · intro h
          exact ((pow_modEq_pow_mod h3 x.1).trans h).trans (pow_modEq_pow_mod h2 x.2).symm
      constructor
      · intro h
        exact ⟨⟨Nat.mod_lt _ hM0, Nat.mod_lt _ hM0⟩, fun p hp => (hiff p hp).mp (h p hp)⟩
      · intro h p hp
        exact (hiff p hp).mpr (h.2 p hp)
    have hsub : resSet s (B * ∏ p ∈ Q, p) ⊆
        range (B * ∏ p ∈ Q, p) ×ˢ range (B * ∏ p ∈ Q, p) := Finset.filter_subset _ _
    have hA := hT₀ _ hsub T hTT₀
    rw [← hcong] at hA
    have hBres := card_resSet hB0 hQ hsQ
    -- N·M² ≤ 4B²·d·cnt·M²
    have hnat : (g4Region T).card ≤ 4 * B ^ 2 * (∏ p ∈ s, p) *
        ((g4Region T).filter (fun x => ∀ p ∈ s, p ^ 2 ∣ 2 ^ x.2 - 3 ^ x.1)).card := by
      have hM2 : 0 < (B * ∏ p ∈ Q, p) ^ 2 := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hM2
      calc (g4Region T).card * (B * ∏ p ∈ Q, p) ^ 2
          ≤ (g4Region T).card *
              (B ^ 2 * (∏ p ∈ s, p) * (resSet s (B * ∏ p ∈ Q, p)).card) :=
            Nat.mul_le_mul_left _ hBres
        _ = B ^ 2 * (∏ p ∈ s, p) * ((resSet s (B * ∏ p ∈ Q, p)).card * (g4Region T).card) := by
            ring
        _ ≤ B ^ 2 * (∏ p ∈ s, p) * (4 * (B * ∏ p ∈ Q, p) ^ 2 *
              ((g4Region T).filter (fun x => ∀ p ∈ s, p ^ 2 ∣ 2 ^ x.2 - 3 ^ x.1)).card) :=
            Nat.mul_le_mul_left _ hA
        _ = _ := by ring
    have hreal : ((g4Region T).card : ℝ) ≤ 4 * B ^ 2 * (∏ p ∈ s, (p : ℝ)) *
        ((g4Region T).filter (fun x => ∀ p ∈ s, p ^ 2 ∣ 2 ^ x.2 - 3 ^ x.1)).card := by
      exact_mod_cast hnat
    have hdr : (0 : ℝ) < ∏ p ∈ s, (p : ℝ) := by exact_mod_cast hd0
    have hJ : 0 ≤ ∏ p ∈ s, ((p : ℝ) ^ t - 1) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hQ p (hsQ hp)).1.one_lt.le
      have := Real.one_le_rpow this ht0.le
      linarith
    rw [Finset.prod_div_distrib]
    have e : ((g4Region T).card : ℝ) / (4 * B ^ 2) *
        ((∏ p ∈ s, ((p : ℝ) ^ t - 1)) / ∏ p ∈ s, (p : ℝ)) =
        (∏ p ∈ s, ((p : ℝ) ^ t - 1)) *
          (((g4Region T).card : ℝ) / (4 * B ^ 2 * ∏ p ∈ s, (p : ℝ))) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hJ
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- 总和
  have hsum : ((g4Region T).card : ℝ) / (4 * B ^ 2) * ∏ p ∈ Q, (1 + ((p : ℝ) ^ t - 1) / p) ≤
      ∑ x ∈ g4Region T, Real.exp (t * excess (2 ^ x.2 - 3 ^ x.1)) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    calc ∑ s ∈ Q.powerset, ((g4Region T).card : ℝ) / (4 * B ^ 2) *
          ∏ p ∈ s, (((p : ℝ) ^ t - 1) / p)
        ≤ ∑ s ∈ Q.powerset, (∏ p ∈ s, ((p : ℝ) ^ t - 1)) *
            (((g4Region T).filter (fun x => ∀ p ∈ s, p ^ 2 ∣ 2 ^ x.2 - 3 ^ x.1)).card : ℝ) :=
          Finset.sum_le_sum hper
      _ = ∑ x ∈ g4Region T, ∑ s ∈ Q.powerset,
            (if ∀ p ∈ s, p ^ 2 ∣ 2 ^ x.2 - 3 ^ x.1 then ∏ p ∈ s, ((p : ℝ) ^ t - 1) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [g4Region, Finset.mem_filter] at hx
          exact sum_powerset_le_exp (Nat.sub_ne_zero_of_lt hx.2.1) ht0.le Q hQp
  -- Z_t(T) ≥ X
  rw [Zt, le_div_iff₀ hNr]
  have hB2 : (0 : ℝ) < 4 * B ^ 2 := by positivity
  calc X * (g4Region T).card = ((g4Region T).card : ℝ) / (4 * B ^ 2) * (4 * X * B ^ 2) := by
        field_simp
    _ ≤ ((g4Region T).card : ℝ) / (4 * B ^ 2) * ∏ p ∈ Q, (1 + ((p : ℝ) ^ t - 1) / p) :=
        mul_le_mul_of_nonneg_left hW (div_nonneg hNr.le hB2.le)
    _ ≤ _ := hsum

/-- Z_t 对 t 单调：t' ≤ t ⇒ Z_{t'}(T) ≤ Z_t(T)（因为 E ≥ 0）。 -/
theorem Zt_mono {t t' : ℝ} (h : t' ≤ t) (T : ℕ) : Zt t' T ≤ Zt t T := by
  unfold Zt
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun x _ =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (excess_nonneg _))

/-- **光滑移位素数（所有 δ, σ > 0） ⇒ G4.1**。 -/
theorem G4_1_of_SSP (h : ∀ δ σ : ℝ, 0 < δ → 0 < σ → SmoothShiftedPrimes δ σ) : G4_1 := by
  intro t ht
  have ht'0 : 0 < min t 1 := lt_min ht one_pos
  have ht'1 : min t 1 ≤ 1 := min_le_right _ _
  have hlim := tendsto_Zt_of_SSP (δ := min t 1 / 3) (σ := min t 1 / 3) (by linarith)
    (by linarith) (by linarith) ht'1 (h _ _ (by linarith) (by linarith))
  exact Filter.tendsto_atTop_mono (fun T => Zt_mono (min_le_left t 1) T) hlim

end Collatz
