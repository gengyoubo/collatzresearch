/-
Ported from E. Merle, "one-obstruction-three-faces-lean", folder `logs23/` (release v1.4/v1.5,
https://github.com/ericmerle3789/one-obstruction-three-faces-lean , DOI 10.5281/zenodo.23498095),
licensed under CC BY 4.0. Changes: module paths and imports adapted to this project, the dependency on
`steiner1978/` removed (only `Lam` was used; it is defined in `CollatzLean.Logs23.Enonces`), the Steiner
corollaries of the original (`Principal.lean`, `steiner_*_nh`, `reduction`) omitted, and edits for
Lean 4.37 / Mathlib v4.37.0-rc1.
-/
import Mathlib

/-!
# Logs23 · statements (from `Logs23_Enonces.lean` and `TwoLog_Enonces.lean` of the original)

`Lam k l = (k + l) log 2 − k log 3` (in the original: `Steiner.Lam`). The final target is `lam_lower`:
for every `k > 20000`, `1/(2^k − 1) ≤ |Lam k l|`.
-/

namespace Logs23

/-- The linear form `Λ = (k + l) log 2 − k log 3`. -/
noncomputable def Lam (k l : ℕ) : ℝ := ((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3

/-- Numerator of the convergent of `log₂ 3` with 100-digit denominator `qBr`. -/
def pBr : ℕ :=
  7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766

/-- The first denominator of a convergent of `log₂ 3` with 100 digits. -/
def qBr : ℕ :=
  4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601

/-- Numerator of the next convergent. -/
def pBr' : ℕ :=
  100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787

/-- Denominator of the next convergent (101 digits). -/
def qBr' : ℕ :=
  63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171

/-- No `L log 2 − k log 3` with `0 < k < qBr'` is closer to `0` than `pBr log 2 − qBr log 3`. -/
def bridge_gap : Prop :=
  ∀ (k : ℕ) (L : ℤ), 0 < k → k < qBr' →
    |(pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3| ≤ |(L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|

/-- The size of the gap. -/
def bridge_value : Prop :=
  (1 : ℝ) / 10 ^ 101 ≤ |(pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3|

/-- The lower bound for `Λ`, for `20000 < k < qBr'`. -/
def lam_lower_bridge : Prop :=
  ∀ k l : ℕ, 20000 < k → k < qBr' → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|

/-- **Final target**: the lower bound for `Λ`, for every `k > 20000`. -/
def lam_lower : Prop :=
  ∀ k l : ℕ, 20000 < k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|

/-- An explicit lower bound for `|b₁ log 2 − b₂ log 3|` when `b₂ ≥ 2^334`, with `ν = Nat.log 2 b₂ + 1`. -/
def two_log_lower : Prop :=
  ∀ b₁ b₂ : ℕ, 2 ^ 334 ≤ b₂ →
    Real.exp (-(10 ^ 12 * ((Nat.log 2 b₂ + 1 : ℕ) : ℝ) ^ 5)) ≤
      |(b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3|

/-- The lower bound for `Λ` needed by Steiner's theorem, for `k ≥ 2^334`. -/
def lam_lower_large : Prop :=
  ∀ k l : ℕ, 2 ^ 334 ≤ k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|

end Logs23
