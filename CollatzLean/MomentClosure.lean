import Mathlib.Data.Nat.ModEq

/-! Integer part of the centred-moment closure test. The analytic error bound
    and the two modular identities are explicit hypotheses. -/
namespace Collatz.MomentClosure

theorem mixed_iff {c D n h k : ℕ}
    (herr : |((D*n : ℕ) : ℤ) - (c : ℤ)| < ((2^h * 3^k : ℕ) : ℤ)) :
    c = D*n ↔ c ≡ D*n [MOD 2^h] ∧ c ≡ D*n [MOD 3^k] := by
  constructor
  · intro e
    rw [e]
    exact ⟨Nat.ModEq.refl _, Nat.ModEq.refl _⟩
  · intro hs
    have hp := Nat.Coprime.pow h k (by decide : Nat.Coprime 2 3)
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hp).mp hs).eq_of_abs_lt herr

theorem budget_iff {c D n h k S R : ℕ}
    (herr : (3:ℤ) * R * |((D*n : ℕ) : ℤ) - (c : ℤ)| < (2:ℤ)^S)
    (hbudget : (2:ℤ)^S ≤ (3:ℤ) * R * ((2^h * 3^k : ℕ) : ℤ)) :
    c = D*n ↔ c ≡ D*n [MOD 2^h] ∧ c ≡ D*n [MOD 3^k] := by
  apply mixed_iff
  have h := lt_of_lt_of_le herr hbudget
  apply Classical.byContradiction
  intro hn
  exact (Int.not_le_of_gt h) (Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp hn) (by omega))

end Collatz.MomentClosure
#print axioms Collatz.MomentClosure.budget_iff

