import CollatzLean.OpenGoals

/-!
# G4.A：重复质因数的小质数部分（以 Yu 型 p 进界为假设）

记 D = 2^S − 3^R（3^R < 2^S），重复质因数的贡献

  E(D) = Σ_{p ∣ D} (v_p(D) − 1)·ln p = ln D − ln rad(D)。

G4 在数学上等价于 E(D) = o(R)（还要用阿基米德的 Baker 下界 Λ ≥ e^{−o(R)}，这里没有形式化）。
按截断 P 拆成小质数部分 `excessSmall P D`（p ≤ P）和大质数部分 `excessLarge P D`（p > P）。

* `YuBound C`：**假设**（Yu 的 p 进对数线性型定理，或 Bugeaud–Laurent 1996 的二对数显式版的推论）：
  对每个素数 p，v_p(2^S − 3^R) ≤ C·p·(1 + ln²S)。
  （p = 2、3 时 v_p = 0，自动成立；p ≥ 5 时 Bugeaud–Laurent 给出 v_p ≪ p/ln²p·max(ln S, 10 ln p)²，
  比这里的形式更强。Mathlib 没有 p 进对数线性型理论，所以只能作为假设，处理方式同 `RhinBound`。）
* `excessSmall_le`：Yu 型界 ⇒ E_small ≤ C·P²·ln P·(1 + ln²S)（显式，无渐近）。
* `G4A θ`：截断 P ≤ R^θ 时 E_small = o(R)，对 S ≤ 2R 一致。
* `g4A_of_yu`：**Yu 型界 ∧ 0 ≤ θ < 1/2 ⇒ G4A θ**。
  证明：取 s = (1 − 2θ)/4，用 ln x ≤ x^s/s 得 E_small ≤ (5C/s³)·R^{1−s}。
* `G4B θ`：大质数部分 E_large = o(R)。**未证**：对这一族数，它和 abc 同样困难。
* `excessSmall_add_excessLarge`：两部分之和是 E(D)；`excess_le_of_G4A_G4B`：G4.A ∧ G4.B ⇒ E(D) = o(R)。

G4 的定义域 2^S ≤ (16/5)^R 蕴含 S ≤ 2R（因为 16/5 < 4），所以 `G4A` 里的 S ≤ 2R 覆盖 G4 的情形；
这一步没有写进 Lean。
-/

namespace Collatz

/-- 重复质因数的总贡献 E(D) = Σ_{p ∣ D} (v_p(D) − 1)·ln p。 -/
noncomputable def excess (D : ℕ) : ℝ :=
  ∑ p ∈ D.primeFactors, ((D.factorization p : ℝ) - 1) * Real.log p

/-- 小质数部分 E_small(P, D) = Σ_{p ∣ D, p ≤ P} (v_p(D) − 1)·ln p。 -/
noncomputable def excessSmall (P D : ℕ) : ℝ :=
  ∑ p ∈ D.primeFactors.filter (fun p => p ≤ P), ((D.factorization p : ℝ) - 1) * Real.log p

/-- 大质数部分 E_large(P, D) = Σ_{p ∣ D, p > P} (v_p(D) − 1)·ln p。 -/
noncomputable def excessLarge (P D : ℕ) : ℝ :=
  ∑ p ∈ D.primeFactors.filter (fun p => ¬ p ≤ P), ((D.factorization p : ℝ) - 1) * Real.log p

theorem excessSmall_add_excessLarge (P D : ℕ) :
    excessSmall P D + excessLarge P D = excess D := by
  unfold excessSmall excessLarge excess
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- **Yu 型 p 进界（假设）**：v_p(2^S − 3^R) ≤ C·p·(1 + ln²S)。 -/
def YuBound (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ R S p : ℕ, 1 ≤ R → 3 ^ R < 2 ^ S → p.Prime →
    (Nat.factorization (2 ^ S - 3 ^ R) p : ℝ) ≤ C * p * (1 + Real.log S ^ 2)

/-- **显式界**：Yu 型界 ⇒ E_small(P, D) ≤ C·P²·ln P·(1 + ln²S)。 -/
theorem excessSmall_le {C : ℝ} (hC : YuBound C) {R S P : ℕ} (hR : 1 ≤ R)
    (hlt : 3 ^ R < 2 ^ S) :
    excessSmall P (2 ^ S - 3 ^ R) ≤ C * (P : ℝ) ^ 2 * Real.log P * (1 + Real.log S ^ 2) := by
  obtain ⟨hC0, hY⟩ := hC
  have hL0 : (0 : ℝ) ≤ 1 + Real.log S ^ 2 := by positivity
  have hlogP : 0 ≤ Real.log P := Real.log_natCast_nonneg P
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hB0 : 0 ≤ C * P * (1 + Real.log S ^ 2) * Real.log P :=
    mul_nonneg (mul_nonneg (mul_nonneg hC0 hP0) hL0) hlogP
  have hterm : ∀ p ∈ (Nat.primeFactors (2 ^ S - 3 ^ R)).filter (fun p => p ≤ P),
      ((Nat.factorization (2 ^ S - 3 ^ R) p : ℝ) - 1) * Real.log p ≤
        C * P * (1 + Real.log S ^ 2) * Real.log P := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpD, hpP⟩ := hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpD
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
    have hpP' : (p : ℝ) ≤ P := by exact_mod_cast hpP
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hlogpP : Real.log p ≤ Real.log P := Real.log_le_log (by linarith) hpP'
    have hv := hY R S p hR hlt hpr
    have h1 : C * p * (1 + Real.log S ^ 2) ≤ C * P * (1 + Real.log S ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpP' hC0) hL0
    have h2 : 0 ≤ C * P * (1 + Real.log S ^ 2) := mul_nonneg (mul_nonneg hC0 hP0) hL0
    calc ((Nat.factorization (2 ^ S - 3 ^ R) p : ℝ) - 1) * Real.log p
        ≤ (Nat.factorization (2 ^ S - 3 ^ R) p : ℝ) * Real.log p := by
          rw [sub_mul, one_mul]; linarith
      _ ≤ (C * p * (1 + Real.log S ^ 2)) * Real.log p := mul_le_mul_of_nonneg_right hv hlogp
      _ ≤ (C * P * (1 + Real.log S ^ 2)) * Real.log P := mul_le_mul h1 hlogpP hlogp h2
  have hcard : ((Nat.primeFactors (2 ^ S - 3 ^ R)).filter (fun p => p ≤ P)).card ≤ P := by
    calc ((Nat.primeFactors (2 ^ S - 3 ^ R)).filter (fun p => p ≤ P)).card
        ≤ (Finset.Icc 1 P).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_Icc]
          exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_lt.le, hp.2⟩
      _ = P := by simp
  unfold excessSmall
  calc _ ≤ ((Nat.primeFactors (2 ^ S - 3 ^ R)).filter (fun p => p ≤ P)).card •
          (C * P * (1 + Real.log S ^ 2) * Real.log P) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = (((Nat.primeFactors (2 ^ S - 3 ^ R)).filter (fun p => p ≤ P)).card : ℝ) *
          (C * P * (1 + Real.log S ^ 2) * Real.log P) := nsmul_eq_mul _ _
    _ ≤ (P : ℝ) * (C * P * (1 + Real.log S ^ 2) * Real.log P) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0
    _ = C * (P : ℝ) ^ 2 * Real.log P * (1 + Real.log S ^ 2) := by ring

/-- **G4.A**（截断 P ≤ R^θ）：对每个 η > 0，R 足够大时，所有 3^R < 2^S ≤ 2^{2R} 都有
E_small(P, 2^S − 3^R) ≤ η·R。 -/
def G4A (θ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ R₀ : ℕ, ∀ R S P : ℕ, R₀ ≤ R → 3 ^ R < 2 ^ S → S ≤ 2 * R →
    (P : ℝ) ≤ (R : ℝ) ^ θ → excessSmall P (2 ^ S - 3 ^ R) ≤ η * R

/-- **G4.B**（截断 P = ⌊R^θ⌋ 之外的大质数部分）：E_large = o(R)。**未证**。 -/
def G4B (θ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ R₀ : ℕ, ∀ R S : ℕ, R₀ ≤ R → 3 ^ R < 2 ^ S → S ≤ 2 * R →
    excessLarge ⌊(R : ℝ) ^ θ⌋₊ (2 ^ S - 3 ^ R) ≤ η * R

/-- **G4.A ∧ G4.B ⇒ E = o(R)**：取 P = ⌊R^θ⌋，两部分各 ≤ (η/2)·R。 -/
theorem excess_le_of_G4A_G4B {θ : ℝ} (hA : G4A θ) (hB : G4B θ) :
    ∀ η : ℝ, 0 < η → ∃ R₀ : ℕ, ∀ R S : ℕ, R₀ ≤ R → 3 ^ R < 2 ^ S → S ≤ 2 * R →
      excess (2 ^ S - 3 ^ R) ≤ η * R := by
  intro η hη
  obtain ⟨R₁, h₁⟩ := hA (η / 2) (by linarith)
  obtain ⟨R₂, h₂⟩ := hB (η / 2) (by linarith)
  refine ⟨max R₁ R₂, fun R S hR hlt hS => ?_⟩
  have hfl : ((⌊(R : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ (R : ℝ) ^ θ :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg R) θ)
  have e₁ := h₁ R S ⌊(R : ℝ) ^ θ⌋₊ (le_of_max_le_left hR) hlt hS hfl
  have e₂ := h₂ R S (le_of_max_le_right hR) hlt hS
  rw [← excessSmall_add_excessLarge ⌊(R : ℝ) ^ θ⌋₊]
  linarith

/-- **Yu 型界 ⇒ G4.A**（θ < 1/2）。取 s = (1 − 2θ)/4：
ln P ≤ ln R ≤ R^s/s，ln S ≤ ln 2R ≤ 2R^s/s，P² ≤ R^{2θ}，于是 E_small ≤ (5C/s³)·R^{1−s}。 -/
theorem g4A_of_yu {C θ : ℝ} (hC : YuBound C) (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) : G4A θ := by
  have hC0 : 0 ≤ C := hC.1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 - 2 * θ) / 4 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  intro η hη
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 5 * C / (s * s * s) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]; exact div_nonneg (by linarith) (le_of_lt (mul_pos (mul_pos hs0 hs0) hs0))
  refine ⟨⌈(A / η) ^ s⁻¹⌉₊ + 1, fun R S P hR hlt hS hP => ?_⟩
  have hR1n : 1 ≤ R := by omega
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR1n
  have hRpos : (0 : ℝ) < R := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (R : ℝ) ^ θ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (R : ℝ) ^ s := ⟨_, rfl⟩
  rw [← ha] at hP
  have hb1 : 1 ≤ b := by rw [hb]; exact Real.one_le_rpow hR1 hs0.le
  have hb0 : 0 ≤ b := by linarith
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.rpow_nonneg hRpos.le θ
  have haR : a ≤ R := by
    rw [ha]
    calc (R : ℝ) ^ θ ≤ (R : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
      _ = R := Real.rpow_one _
  -- a·a·(b·b·b·b) = R^{2θ + 4s} = R
  have key : a * a * (b * b * b * b) = R := by
    rw [ha, hb, ← Real.rpow_add hRpos, ← Real.rpow_add hRpos, ← Real.rpow_add hRpos,
      ← Real.rpow_add hRpos, ← Real.rpow_add hRpos]
    convert Real.rpow_one (R : ℝ) using 2
    rw [hs]; ring
  -- ln P ≤ b/s
  have hlogR : Real.log R ≤ b / s := by
    rw [hb]; exact Real.log_le_rpow_div hRpos.le hs0
  have hlogP : Real.log P ≤ b / s := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact div_nonneg hb0 hs0.le
    · have hPpos : (0 : ℝ) < P := by exact_mod_cast h0
      exact (Real.log_le_log hPpos (hP.trans haR)).trans hlogR
  -- ln S ≤ 2b/s
  have hlogS : Real.log S ≤ 2 * b / s := by
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact div_nonneg (by linarith) hs0.le
    · have hSpos : (0 : ℝ) < S := by exact_mod_cast h0
      have hS2 : (S : ℝ) ≤ 2 * R := by exact_mod_cast hS
      have h2R : (0 : ℝ) ≤ 2 * R := by linarith
      have h2s : (2 : ℝ) ^ s ≤ 2 := by
        calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
          _ = 2 := Real.rpow_one 2
      calc Real.log S ≤ Real.log (2 * R) := Real.log_le_log hSpos hS2
        _ ≤ (2 * (R : ℝ)) ^ s / s := Real.log_le_rpow_div h2R hs0
        _ = (2 : ℝ) ^ s * b / s := by
          rw [Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) hRpos.le, ← hb]
        _ ≤ 2 * b / s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2s hb0) hs0.le
  -- 1 + ln²S ≤ 5t，t = b²/s²
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = b * b / (s * s) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht, one_le_div₀ (mul_pos hs0 hs0)]
    have e1 : s * s ≤ 1 * 1 := mul_le_mul hs1 hs1 hs0.le zero_le_one
    have e2 : 1 * 1 ≤ b * b := mul_le_mul hb1 hb1 zero_le_one hb0
    linarith
  have hL2 : Real.log S ^ 2 ≤ 4 * t := by
    have hlogS0 : 0 ≤ Real.log S := Real.log_natCast_nonneg S
    have hsq := mul_self_le_mul_self hlogS0 hlogS
    rw [ht]
    calc Real.log S ^ 2 = Real.log S * Real.log S := sq _
      _ ≤ 2 * b / s * (2 * b / s) := hsq
      _ = 4 * (b * b / (s * s)) := by ring
  have h1L : 1 + Real.log S ^ 2 ≤ 5 * t := by linarith
  -- 合并
  have hE := excessSmall_le hC (P := P) hR1n hlt
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hPa2 : (P : ℝ) ^ 2 ≤ a * a := by rw [sq]; exact mul_self_le_mul_self hP0 hP
  have haa : 0 ≤ C * (a * a) := mul_nonneg hC0 (mul_nonneg ha0 ha0)
  have hbig : C * (P : ℝ) ^ 2 * Real.log P * (1 + Real.log S ^ 2) ≤
      C * (a * a) * (b / s) * (5 * t) := by
    have e1 : C * (P : ℝ) ^ 2 ≤ C * (a * a) := mul_le_mul_of_nonneg_left hPa2 hC0
    have e2 : C * (P : ℝ) ^ 2 * Real.log P ≤ C * (a * a) * (b / s) :=
      mul_le_mul e1 hlogP (Real.log_natCast_nonneg P) haa
    exact mul_le_mul e2 h1L (by positivity) (mul_nonneg haa (div_nonneg hb0 hs0.le))
  have hid : C * (a * a) * (b / s) * (5 * t) = A * (a * a * (b * b * b)) := by
    rw [hA, ht]; ring
  -- b ≥ A/η
  have hbA : A / η ≤ b := by
    have hAη : 0 ≤ A / η := div_nonneg hA0 hη.le
    have hceil : (A / η) ^ s⁻¹ ≤ (R : ℝ) := by
      have h1 := Nat.le_ceil ((A / η) ^ s⁻¹)
      have h2 : ((⌈(A / η) ^ s⁻¹⌉₊ : ℕ) : ℝ) ≤ R := by
        exact_mod_cast (Nat.le_succ _).trans hR
      linarith
    calc A / η = ((A / η) ^ s⁻¹) ^ s := (Real.rpow_inv_rpow hAη hs0.ne').symm
      _ ≤ (R : ℝ) ^ s := Real.rpow_le_rpow (Real.rpow_nonneg hAη _) hceil hs0.le
      _ = b := hb.symm
  have hηb : A ≤ b * η := (div_le_iff₀ hη).mp hbA
  have hm0 : 0 ≤ a * a * (b * b * b) :=
    mul_nonneg (mul_nonneg ha0 ha0) (mul_nonneg (mul_nonneg hb0 hb0) hb0)
  calc excessSmall P (2 ^ S - 3 ^ R)
      ≤ C * (P : ℝ) ^ 2 * Real.log P * (1 + Real.log S ^ 2) := hE
    _ ≤ C * (a * a) * (b / s) * (5 * t) := hbig
    _ = A * (a * a * (b * b * b)) := hid
    _ ≤ (b * η) * (a * a * (b * b * b)) := mul_le_mul_of_nonneg_right hηb hm0
    _ = η * (a * a * (b * b * b * b)) := by ring
    _ = η * R := by rw [key]

/-! ## 平方部分：ln rad(D) 的夹逼与 E ≤ 2 ln b ≤ 2E

把 D 写成 D = b²·a、a 无平方因子（`Nat.sq_mul_squarefree` 保证存在，b² 是最大平方因子）。
* `log_rad_sandwich`：ln D − 2 ln b ≤ ln rad(D) ≤ ln D（a ∣ rad D；rad D ≤ D）。
  **a 无平方因子是必要的**：D = p⁵、b = p 时左边 3 ln p > ln p = ln rad D。
* `log_rad_sandwich_div`：同除以 S·ln 2（S ≥ 1）。
* `excess_eq`：E(D) = ln D − ln rad(D)。
* `excess_le_two_log_b`：E ≤ 2 ln b ≤ 2E（第二个不等号用 rad D ∣ b·a）。
  所以 E = o(R) ⇔ ln b = o(R)：G4 等价于「最大平方因子 b² 满足 ln b = o(R)」（再加 Baker 下界）。
-/

/-- E(D) = ln D − ln rad(D)。 -/
theorem excess_eq (D : ℕ) :
    excess D = Real.log D - Real.log (UniqueFactorizationMonoid.radical D : ℕ) := by
  have hrad : Real.log ((UniqueFactorizationMonoid.radical D : ℕ) : ℝ) =
      ∑ p ∈ D.primeFactors, Real.log p := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hrad, Real.log_nat_eq_sum_factorization D]
  simp only [Finsupp.sum, Nat.support_factorization]
  rw [← Finset.sum_sub_distrib]
  unfold excess
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- D = b²·a ⇒ ln D = 2 ln b + ln a。 -/
theorem log_eq_of_sq_mul {D a b : ℕ} (hab : b ^ 2 * a = D) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    Real.log D = 2 * Real.log b + Real.log a := by
  have hDcast : (D : ℝ) = (b : ℝ) ^ 2 * a := by exact_mod_cast hab.symm
  rw [hDcast, Real.log_mul (pow_ne_zero 2 (by exact_mod_cast hb0)) (by exact_mod_cast ha0),
    Real.log_pow]
  try norm_num

theorem ne_zero_of_sq_mul {D a b : ℕ} (hD : D ≠ 0) (hab : b ^ 2 * a = D) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · rintro rfl
    rw [mul_zero] at hab
    exact hD hab.symm
  · rintro rfl
    rw [zero_pow two_ne_zero, zero_mul] at hab
    exact hD hab.symm

/-- **夹逼**：D = b²·a、a 无平方因子 ⇒ ln D − 2 ln b ≤ ln rad(D) ≤ ln D。 -/
theorem log_rad_sandwich {D a b : ℕ} (hD : D ≠ 0) (hab : b ^ 2 * a = D) (ha : Squarefree a) :
    Real.log D - 2 * Real.log b ≤ Real.log (UniqueFactorizationMonoid.radical D : ℕ) ∧
      Real.log (UniqueFactorizationMonoid.radical D : ℕ) ≤ Real.log D := by
  obtain ⟨ha0, hb0⟩ := ne_zero_of_sq_mul hD hab
  have hlogD := log_eq_of_sq_mul hab ha0 hb0
  have hradpos : (0 : ℝ) < (UniqueFactorizationMonoid.radical D : ℕ) := by
    exact_mod_cast Nat.radical_pos D
  constructor
  · have hdvd : a ∣ (UniqueFactorizationMonoid.radical D : ℕ) :=
      (UniqueFactorizationMonoid.dvd_radical_iff ha.isRadical hD).mpr
        ⟨b ^ 2, by rw [← hab]; ring⟩
    have hle : a ≤ (UniqueFactorizationMonoid.radical D : ℕ) :=
      Nat.le_of_dvd (Nat.radical_pos D) hdvd
    have h : Real.log a ≤ Real.log (UniqueFactorizationMonoid.radical D : ℕ) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha0) (by exact_mod_cast hle)
    linarith
  · exact Real.log_le_log hradpos (by exact_mod_cast Nat.radical_le_self_iff.mpr hD)

/-- 夹逼式同除以 S·ln 2（S ≥ 1）。 -/
theorem log_rad_sandwich_div {D a b S : ℕ} (hD : D ≠ 0) (hab : b ^ 2 * a = D)
    (ha : Squarefree a) (hS : 1 ≤ S) :
    (Real.log D - 2 * Real.log b) / (S * Real.log 2) ≤
        Real.log (UniqueFactorizationMonoid.radical D : ℕ) / (S * Real.log 2) ∧
      Real.log (UniqueFactorizationMonoid.radical D : ℕ) / (S * Real.log 2) ≤
        Real.log D / (S * Real.log 2) := by
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hpos : (0 : ℝ) < S * Real.log 2 :=
    mul_pos (by linarith) (Real.log_pos one_lt_two)
  obtain ⟨h1, h2⟩ := log_rad_sandwich hD hab ha
  exact ⟨div_le_div_of_nonneg_right h1 hpos.le, div_le_div_of_nonneg_right h2 hpos.le⟩

/-- **E ≤ 2 ln b ≤ 2E**（D = b²·a、a 无平方因子）。 -/
theorem excess_le_two_log_b {D a b : ℕ} (hD : D ≠ 0) (hab : b ^ 2 * a = D)
    (ha : Squarefree a) :
    excess D ≤ 2 * Real.log b ∧ 2 * Real.log b ≤ 2 * excess D := by
  obtain ⟨ha0, hb0⟩ := ne_zero_of_sq_mul hD hab
  have hlogD := log_eq_of_sq_mul hab ha0 hb0
  have hE := excess_eq D
  have hradpos : (0 : ℝ) < (UniqueFactorizationMonoid.radical D : ℕ) := by
    exact_mod_cast Nat.radical_pos D
  have h1 := (log_rad_sandwich hD hab ha).1
  -- rad D ∣ b·a
  have hdvd : (UniqueFactorizationMonoid.radical D : ℕ) ∣ b * a := by
    rw [← hab]
    calc (UniqueFactorizationMonoid.radical (b ^ 2 * a) : ℕ)
        ∣ UniqueFactorizationMonoid.radical (b ^ 2) * UniqueFactorizationMonoid.radical a :=
          UniqueFactorizationMonoid.radical_mul_dvd
      _ = UniqueFactorizationMonoid.radical b * UniqueFactorizationMonoid.radical a := by
          rw [UniqueFactorizationMonoid.radical_pow b two_ne_zero]
      _ ∣ b * a := mul_dvd_mul UniqueFactorizationMonoid.radical_dvd_self
          UniqueFactorizationMonoid.radical_dvd_self
  have hle : (UniqueFactorizationMonoid.radical D : ℕ) ≤ b * a :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hb0 ha0)) hdvd
  have h3 : Real.log (UniqueFactorizationMonoid.radical D : ℕ) ≤ Real.log b + Real.log a := by
    rw [← Real.log_mul (by exact_mod_cast hb0) (by exact_mod_cast ha0)]
    exact Real.log_le_log hradpos (by exact_mod_cast hle)
  constructor
  · linarith
  · linarith

end Collatz
