import CollatzLean.G8Split

/-! # G8.1：窄带内必有负进位

0 < S − R log₂ 3 < 1 用整数不等式 3^R < 2^S < 2*3^R 表示。
G8.1 尚待证明。以下证明负进位判据，以及与 G3 的逻辑关系。
-/

namespace Collatz.G8
open Split

/-- 对所有正分母的非空串，满秩恰好等价于存在 −1 进位。 -/
theorem full_iff_neg_carry (w : ℕ → Bool) {S : ℕ} (hS : 1 ≤ S)
    (hlt : 3^wOdd w S < 2^S) :
    Full w S ↔ ∃ t < S, fcarry w S t = -1 := by
  constructor
  · intro hf
    by_contra! hall
    have hn : ∀ t < S, (0:ℤ) ≤ fcarry w S t := by
      intro t ht
      have := fcarry_ge w hlt ht
      have := hall t ht
      omega
    have hm := carryNum_mono w S (d := fun _ => 0) (d' := fcarry w S) hn
    rw [carryNum_zero w (fun _ => rfl), carryNum_fcarry w hlt] at hm
    apply (full_iff hlt).mp hf
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold rmd Dz at hm
    rw [rotN, show (2:ℤ)^S-3^wOdd w S = ((2^S-3^wOdd w S : ℕ) : ℤ) by
      rw [Nat.cast_sub hlt.le]; push_cast; rfl, ← Int.natCast_mod] at hm
    omega
  · rintro ⟨t, ht, he⟩
    apply (full_iff_odd_carry w hS hlt).mpr
    exact ⟨t, ht, by rw [he, Int.even_iff]; decide⟩

/-- 窄带。 -/
def Narrow (S R : ℕ) : Prop := 3^R < 2^S ∧ 2^S < 2*3^R

/-- 只要 R ≥ 2，本原串若给出整数循环，商便至少为 3。 -/
theorem quotient_ge_three {w : ℕ → Bool} {S : ℕ} (hS : 1 ≤ S)
    (hw : WordPrimitive w S) (hlt : 3^wOdd w S < 2^S) (hr : 2 ≤ wOdd w S)
    (hd : (2^S-3^wOdd w S) ∣ wRem w S) : 3 ≤ quotient w S := by
  have hs : 2 < S := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 3) hr
    omega
  obtain ⟨hp,hpbits⟩ := boehm_sontacchi hlt hd
  have he : ∀ t < S, w t = trajWord (quotient w S) t := by
    intro t ht
    apply bit_inj
    rw [bit_trajWord]
    exact (hpbits t ht).symm
  have hne : T^[2] (quotient w S) ≠ quotient w S :=
    (primitive_iff hS hp he).mp hw 2 (by decide) hs
  by_contra! h
  apply hne
  generalize quotient w S = x at h ⊢
  interval_cases x <;> decide

/-- 补区间的进位命题，保留独立阈值。 -/
def Outside : Prop :=
  ∃ K : ℕ, ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S →
    K < wOdd w S → 2*3^wOdd w S ≤ 2^S → ∃ t < S, fcarry w S t = -1

end Collatz.G8

namespace Collatz
open G8 G8.Split

/-- G8.1（待证）：在窄带中，奇数步数充分大的本原串必有一次 −1 进位。 -/
def G8_1 : Prop :=
  ∃ K : ℕ, ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S →
    K < wOdd w S → Narrow S (wOdd w S) → ∃ t < S, fcarry w S t = -1

theorem G8_iff_narrow_and_outside : G8 ↔ G8_1 ∧ Outside := by
  constructor
  · rintro ⟨K,h⟩
    have allw : ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S →
        max K 1 < wOdd w S → 3^wOdd w S < 2^S → ∃ t < S, fcarry w S t = -1 := by
      intro w S hS hw hk hlt
      apply (full_iff_neg_carry w hS hlt).mp
      apply (full_iff hlt).mpr
      intro hd
      have ha := quotient_ge_three hS hw hlt (by omega) hd
      exact (full_iff hlt).mp (h w S hS hw hlt ha (by omega)) hd
    refine ⟨⟨max K 1, fun w S hS hw hk hn => allw w S hS hw hk hn.1⟩,
      ⟨max K 1, ?_⟩⟩
    intro w S hS hw hk hwide
    have : 0 < 3^wOdd w S := by positivity
    exact allw w S hS hw hk (by omega)
  · rintro ⟨⟨K,h⟩,⟨L,g⟩⟩
    refine ⟨max K L, ?_⟩
    intro w S hS hw hlt _ hk
    apply (full_iff_neg_carry w hS hlt).mpr
    rcases lt_or_ge (2^S) (2*3^wOdd w S) with hn | ho
    · exact h w S hS hw (by omega) ⟨hlt,hn⟩
    · exact g w S hS hw (by omega) ho

theorem G3_iff_G8_1_and_outside : G3 ↔ G8_1 ∧ Outside :=
  G8_iff_G3.symm.trans G8_iff_narrow_and_outside

end Collatz
