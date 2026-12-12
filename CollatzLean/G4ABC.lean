import Mathlib
import CollatzLean.G4Small
import CollatzLean.G5UT

/-!
# G4 的归约：ABC ⇒ G4，以及 G4 ⇔ 平方满部分 E(D) = o(S)

G4（`OpenGoals.lean`）就是 ABC 不等式在 a = 3^R、b = D = 2^S − 3^R、c = 2^S 上的特殊形式：
  2^S ≤ K_ε·(6·rad D)^{1+ε}。
这个文件把它拆开：

1. `G4_of_ABC`：ABC 猜想（`ABC`，写成 `def … : Prop`）⇒ G4。
   只用到 rad(3^R·D·2^S) ∣ 6·rad D（`rad_abc_dvd`），不需要任何数值计算。
2. `G4E`：平方满部分的 o(S) 界——对任意 ε > 0，存在 C 使
   E(D) = ln D − ln rad D ≤ ε·S·ln2 + C。
3. `G4E_of_G4`（**无条件**）：G4 ⇒ G4E。
4. `G4_of_G4E`：Rhin/Baker 型下界 Λ ≥ C·S^{−μ}（`RhinBound`）+ G4E ⇒ G4。
   关键是 G5UT 的展开 ln D ≥ S ln2 + ln C − μ ln S − 1（`G5.log_D_ge_of_rhin`）：
   c = 2^S 与 D 只差 S 的多项式倍，在 ε 面前可以忽略。
5. `G4_iff_G4E`：在 Rhin 型下界之下，**G4 ⇔ G4E**。
   所以 G4 的全部难度都在「D 的平方满部分是 D^{o(1)}」上。
6. `G4E_of_G4A_G4B`：G4.A ∧ G4.B ⇒ G4E（`G4Small.lean` 的拆分）；
   `G4_of_G4A_G4B`：再加 Rhin 型下界 ⇒ G4。
   G4.A 在 Yu 型 p 进界下已证（`G4Small.lean`），**唯一没解决的是 G4.B**（大素数的平方因子）。

**已写入 Lean（待 CI 编译确认）。**
-/

namespace Collatz

/-! ## 0. ABC 猜想（假设） -/

/-- **ABC 猜想（假设）**：对任意 ε > 0，存在 K > 0，使所有互素的正整数 a + b = c 都有
c ≤ K·rad(abc)^{1+ε}。这里只作为命题，不在 Lean 中证明。 -/
def ABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

/-! ## 1. 小引理 -/

/-- rad(3^R·D·2^S) ∣ 6·rad(D)。 -/
theorem rad_abc_dvd (R S D : ℕ) :
    UniqueFactorizationMonoid.radical (3 ^ R * D * 2 ^ S) ∣
      6 * UniqueFactorizationMonoid.radical D := by
  have h3 : UniqueFactorizationMonoid.radical (3 ^ R) ∣ 3 :=
    dvd_trans UniqueFactorizationMonoid.radical_pow_dvd UniqueFactorizationMonoid.radical_dvd_self
  have h2 : UniqueFactorizationMonoid.radical (2 ^ S) ∣ 2 :=
    dvd_trans UniqueFactorizationMonoid.radical_pow_dvd UniqueFactorizationMonoid.radical_dvd_self
  calc UniqueFactorizationMonoid.radical (3 ^ R * D * 2 ^ S)
      ∣ UniqueFactorizationMonoid.radical (3 ^ R * D) *
          UniqueFactorizationMonoid.radical (2 ^ S) :=
        UniqueFactorizationMonoid.radical_mul_dvd
    _ ∣ (UniqueFactorizationMonoid.radical (3 ^ R) * UniqueFactorizationMonoid.radical D) *
          UniqueFactorizationMonoid.radical (2 ^ S) :=
        mul_dvd_mul_right UniqueFactorizationMonoid.radical_mul_dvd _
    _ ∣ (3 * UniqueFactorizationMonoid.radical D) * 2 :=
        mul_dvd_mul (mul_dvd_mul_right h3 _) h2
    _ = 6 * UniqueFactorizationMonoid.radical D := by ring

theorem g4abc_D_cast {R S : ℕ} (hlt : 3 ^ R < 2 ^ S) :
    ((2 ^ S - 3 ^ R : ℕ) : ℝ) = (2 : ℝ) ^ S - 3 ^ R := by
  rw [Nat.cast_sub hlt.le]
  norm_num

theorem g4abc_D_pos {R S : ℕ} (hlt : 3 ^ R < 2 ^ S) : (0 : ℝ) < ((2 ^ S - 3 ^ R : ℕ) : ℝ) := by
  exact_mod_cast Nat.sub_pos_of_lt hlt

/-- ln D ≤ S·ln2。 -/
theorem g4abc_log_D_le {R S : ℕ} (hlt : 3 ^ R < 2 ^ S) :
    Real.log ((2 ^ S - 3 ^ R : ℕ) : ℝ) ≤ S * Real.log 2 := by
  rw [← Real.log_pow]
  apply Real.log_le_log (g4abc_D_pos hlt)
  rw [g4abc_D_cast hlt]
  have : (0 : ℝ) < 3 ^ R := by positivity
  linarith

/-- E(D) ≤ ln D。 -/
theorem excess_le_log (D : ℕ) : excess D ≤ Real.log D := by
  rw [excess_eq]
  have := Real.log_natCast_nonneg (UniqueFactorizationMonoid.radical D)
  linarith

/-- 3^R < 2^S ⇒ R < S。 -/
theorem g4abc_R_lt_S {R S : ℕ} (hlt : 3 ^ R < 2 ^ S) : (R : ℝ) < S := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h : (3 : ℝ) ^ R < (2 : ℝ) ^ S := by exact_mod_cast hlt
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  have : (R : ℝ) * Real.log 2 ≤ R * Real.log 3 :=
    mul_le_mul_of_nonneg_left h23.le (Nat.cast_nonneg R)
  exact lt_of_mul_lt_mul_right (by linarith : (R : ℝ) * Real.log 2 < S * Real.log 2) hl2.le

/-- 2^S ≤ (16/5)^R ⇒ S ≤ 2R。 -/
theorem g4abc_S_le_two_R {R S : ℕ} (h16 : (2 : ℝ) ^ S ≤ (16 / 5 : ℝ) ^ R) : (S : ℝ) ≤ 2 * R := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by positivity) h16
  rw [Real.log_pow, Real.log_pow] at hl
  have h4 : Real.log (16 / 5 : ℝ) ≤ 2 * Real.log 2 := by
    have h1 : Real.log (16 / 5 : ℝ) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have e4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have e : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [e4, Real.log_pow]
      norm_num
    linarith
  have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg R)
  exact le_of_mul_le_mul_right (by linarith : (S : ℝ) * Real.log 2 ≤ (2 * R) * Real.log 2) hl2

/-! ## 2. ABC ⇒ G4 -/

/-- **ABC ⇒ G4**：取 a = 3^R、b = 2^S − 3^R、c = 2^S，再用 rad(abc) ≤ 6·rad(D)。 -/
theorem G4_of_ABC (h : ABC) : G4 := by
  intro ε hε
  obtain ⟨K, hK, hABC⟩ := h ε hε
  refine ⟨K, hK, fun R S _ _ hlt _ => ?_⟩
  have hb : 0 < 2 ^ S - 3 ^ R := Nat.sub_pos_of_lt hlt
  have hsum : 3 ^ R + (2 ^ S - 3 ^ R) = 2 ^ S := Nat.add_sub_of_le hlt.le
  have hcop : Nat.Coprime (3 ^ R) (2 ^ S - 3 ^ R) :=
    (Nat.coprime_sub_self_right hlt.le).mpr (Nat.Coprime.pow R S (by decide : Nat.Coprime 3 2))
  have key := hABC (3 ^ R) (2 ^ S - 3 ^ R) (2 ^ S) (by positivity) hb hsum hcop
  have hle := Nat.le_of_dvd
    (by have := Nat.radical_pos (2 ^ S - 3 ^ R); omega) (rad_abc_dvd R S (2 ^ S - 3 ^ R))
  have hrle : ((UniqueFactorizationMonoid.radical (3 ^ R * (2 ^ S - 3 ^ R) * 2 ^ S) : ℕ) : ℝ) ≤
      6 * ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hc : ((2 ^ S : ℕ) : ℝ) = (2 : ℝ) ^ S := by norm_cast
  rw [hc] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hrle (by linarith)) hK.le)

/-! ## 3. G4E：平方满部分 E(D) = o(S) -/

/-- **G4E**：对任意 ε > 0，存在 C，使所有 3^R < 2^S ≤ (16/5)^R 都有
E(2^S − 3^R) ≤ ε·S·ln2 + C（即 rad D ≥ D·2^{−εS}/e^C）。 -/
def G4E : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ R S : ℕ, 1 ≤ R → 1 ≤ S → 3 ^ R < 2 ^ S →
    (2 : ℝ) ^ S ≤ (16 / 5 : ℝ) ^ R →
    excess (2 ^ S - 3 ^ R) ≤ ε * (S * Real.log 2) + C

/-- **G4 ⇒ G4E**（无条件）。 -/
theorem G4E_of_G4 (h : G4) : G4E := by
  intro ε hε
  obtain ⟨K, hK, hG⟩ := h ε hε
  refine ⟨|Real.log K + (1 + ε) * Real.log 6|, fun R S hR hS hlt h16 => ?_⟩
  have hG' := hG R S hR hS hlt h16
  have hr0 : (0 : ℝ) < ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos _
  have h6 : (0 : ℝ) < 6 * ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ) := by
    linarith
  have hpow : 0 < (6 * ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ)) ^ (1 + ε) :=
    Real.rpow_pos_of_pos h6 _
  have h2pos : (0 : ℝ) < 2 ^ S := by positivity
  have hlog := Real.log_le_log h2pos hG'
  rw [Real.log_mul hK.ne' hpow.ne', Real.log_rpow h6,
    Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hr0.ne', Real.log_pow] at hlog
  have hex := excess_eq (2 ^ S - 3 ^ R)
  have hD := g4abc_log_D_le hlt
  have hε1 : (0 : ℝ) ≤ 1 + ε := by linarith
  have hm := mul_le_mul_of_nonneg_left hD hε1
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hX : 0 ≤ ε * (S * Real.log 2) :=
    mul_nonneg hε.le (mul_nonneg (Nat.cast_nonneg S) hl2.le)
  have habs := le_abs_self (Real.log K + (1 + ε) * Real.log 6)
  have habs0 := abs_nonneg (Real.log K + (1 + ε) * Real.log 6)
  rcases le_or_gt (excess (2 ^ S - 3 ^ R)) 0 with hE | hE
  · linarith
  · have hεE : 0 ≤ ε * excess (2 ^ S - 3 ^ R) := mul_nonneg hε.le hE.le
    have e : (1 + ε) * (Real.log 6 +
          Real.log ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ)) =
        (1 + ε) * Real.log 6 + (1 + ε) * Real.log ((2 ^ S - 3 ^ R : ℕ) : ℝ) -
          (1 + ε) * excess (2 ^ S - 3 ^ R) := by
      rw [hex]; ring
    linarith

/-! ## 4. Rhin 型下界 + G4E ⇒ G4 -/

/-- **Rhin/Baker 型下界 + G4E ⇒ G4**。
（0 < C ≤ 1、μ ≥ 0 不失一般性：Rhin 型下界对更小的 C、更大的 μ 仍成立。） -/
theorem G4_of_G4E {C μ : ℝ} (hRh : RhinBound C μ) (hC : 0 < C) (hC1 : C ≤ 1) (hμ : 0 ≤ μ)
    (hE : G4E) : G4 := by
  intro ε hε
  have hε1 : (0 : ℝ) < 1 + ε := by linarith
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hne2 : (1 + ε) * (μ + 1) ≠ 0 := (mul_pos hε1 (by linarith)).ne'
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ (1 + ε) * η = ε / 2 :=
    ⟨ε / 2 / (1 + ε), div_pos (half_pos hε) hε1, mul_div_cancel₀ _ hε1.ne'⟩
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + ε) * (μ + 1) * δ = ε * Real.log 2 / 2 :=
    ⟨ε * Real.log 2 / 2 / ((1 + ε) * (μ + 1)),
      div_pos (half_pos (mul_pos hε hl2)) (mul_pos hε1 (by linarith)), mul_div_cancel₀ _ hne2⟩
  obtain ⟨C₁, hC₁⟩ := hE η hη0
  refine ⟨Real.exp (-((1 + ε) * (Real.log C - 1 - C₁) + (1 + ε) * μ * (1 + Real.log δ)) -
      (1 + ε) * Real.log 6), Real.exp_pos _, fun R S hR hS hlt h16 => ?_⟩
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  -- ln D ≥ S ln2 + ln C − μ ln S − 1（G5UT）
  have hL := G5.log_D_ge_of_rhin (K := S) (fun k j hk _ hkj => hRh k j hk hkj)
    hC hC1 hμ hS le_rfl hlt
  rw [← g4abc_D_cast hlt] at hL
  -- E ≤ η·S ln2 + C₁
  have hEb := hC₁ R S hR hS hlt h16
  have hex := excess_eq (2 ^ S - 3 ^ R)
  -- ln S ≤ δS − 1 − ln δ
  have hSb : Real.log S ≤ δ * S - 1 - Real.log δ := by
    have := Real.log_le_sub_one_of_pos (mul_pos hδ0 hS0)
    rw [Real.log_mul hδ0.ne' hS0.ne'] at this
    linarith
  have hBr : S * Real.log 2 + Real.log C - μ * Real.log S - 1 - η * (S * Real.log 2) - C₁ ≤
      Real.log ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ) := by
    linarith
  have p1 := mul_le_mul_of_nonneg_left hBr hε1.le
  have p2 : (1 + ε) * η * (S * Real.log 2) = ε / 2 * (S * Real.log 2) := by rw [hη]
  have p3 := mul_le_mul_of_nonneg_left hSb (mul_nonneg hε1.le hμ)
  have p4 : (1 + ε) * μ * (δ * S) ≤ (1 + ε) * (μ + 1) * δ * S := by
    have : 0 ≤ (1 + ε) * (δ * S) := mul_nonneg hε1.le (mul_nonneg hδ0.le hS0.le)
    linarith
  have p5 : (1 + ε) * (μ + 1) * δ * S = ε * Real.log 2 / 2 * S := by rw [hδ]
  have hmain : S * Real.log 2 ≤
      (-((1 + ε) * (Real.log C - 1 - C₁) + (1 + ε) * μ * (1 + Real.log δ)) -
        (1 + ε) * Real.log 6) +
      (Real.log 6 + Real.log ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ)) *
        (1 + ε) := by
    linarith
  have hr0 : (0 : ℝ) < ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos _
  have h6 : (0 : ℝ) < 6 * ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ) := by
    linarith
  have h2pos : (0 : ℝ) < 2 ^ S := by positivity
  have h2 : (2 : ℝ) ^ S = Real.exp (S * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log h2pos]
  rw [h2, Real.rpow_def_of_pos h6, Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hr0.ne',
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr hmain

/-- **在 Rhin/Baker 型下界之下，G4 ⇔ G4E**：G4 的难度全部在平方满部分上。 -/
theorem G4_iff_G4E {C μ : ℝ} (hRh : RhinBound C μ) (hC : 0 < C) (hC1 : C ≤ 1) (hμ : 0 ≤ μ) :
    G4 ↔ G4E :=
  ⟨G4E_of_G4, G4_of_G4E hRh hC hC1 hμ⟩

/-! ## 5. 与 G4.A / G4.B 的拆分衔接 -/

/-- **G4.A ∧ G4.B ⇒ G4E**：R ≥ R₀ 时 E ≤ (ε ln2)·R ≤ ε·S ln2；
R < R₀ 时 E ≤ ln D ≤ S ln2 ≤ 2R₀ ln2。 -/
theorem G4E_of_G4A_G4B {θ : ℝ} (hA : G4A θ) (hB : G4B θ) : G4E := by
  intro ε hε
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R₀, h₀⟩ := excess_le_of_G4A_G4B hA hB (ε * Real.log 2) (mul_pos hε hl2)
  refine ⟨2 * R₀ * Real.log 2, fun R S _ _ hlt h16 => ?_⟩
  have hRS := g4abc_R_lt_S hlt
  have hS2R := g4abc_S_le_two_R h16
  have hX : 0 ≤ ε * (S * Real.log 2) :=
    mul_nonneg hε.le (mul_nonneg (Nat.cast_nonneg S) hl2.le)
  have hC0 : 0 ≤ 2 * (R₀ : ℝ) * Real.log 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hl2.le
  rcases le_or_gt R₀ R with hR₀ | hR₀
  · have hS2 : S ≤ 2 * R := by exact_mod_cast hS2R
    have h := h₀ R S hR₀ hlt hS2
    have : ε * Real.log 2 * R ≤ ε * Real.log 2 * S :=
      mul_le_mul_of_nonneg_left hRS.le (mul_pos hε hl2).le
    linarith
  · have h1 := excess_le_log (2 ^ S - 3 ^ R)
    have h2 := g4abc_log_D_le hlt
    have hRR : (R : ℝ) ≤ R₀ := by exact_mod_cast hR₀.le
    have hS' : (S : ℝ) ≤ 2 * R₀ := by linarith
    have := mul_le_mul_of_nonneg_right hS' hl2.le
    linarith

/-- **G4.A ∧ G4.B + Rhin/Baker 型下界 ⇒ G4**。 -/
theorem G4_of_G4A_G4B {θ C μ : ℝ} (hA : G4A θ) (hB : G4B θ) (hRh : RhinBound C μ)
    (hC : 0 < C) (hC1 : C ≤ 1) (hμ : 0 ≤ μ) : G4 :=
  G4_of_G4E hRh hC hC1 hμ (G4E_of_G4A_G4B hA hB)

end Collatz
