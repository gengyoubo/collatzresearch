import CollatzLean.G2LogE2Rows

/-! # G2：有限短块表的核验 -/
namespace Collatz.G2LogE2.Orbit
open Finset Real
noncomputable section
variable {S : ℕ} (o : Orbit S) {p q t m : ℕ}

def floorZ (p t : ℕ) : ℝ := if o.w t = o.w (t+p+p) then 2 else 1

def Checks (p t m : ℕ) : Prop :=
  |diff o.B p t m| < 1 + o.D t m ∧ (|diff o.B p t m| < 1 ∨ |diff o.B p t m| = 10/9) ∧
  (diff o.B p t m = 0 → ∀ j < m, o.w (t+j) = o.w (t+p+j)) ∧
  (∀ j < m, |diff o.B p t j| ≤ o.floorZ p t) ∧
  15/23 * (∑ j ∈ range m, avg o.D p t j) + |∑ j ∈ range m, diff o.B p t j| ≤
    (m:ℝ)*o.floorZ p t

private theorem fa (P : ℕ → Prop) (n : ℕ) :
    (∀ j < n+1, P j) ↔ (∀ j < n, P j) ∧ P n := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega),h n (by omega)⟩
  · rintro ⟨a,b⟩ j hj
    by_cases h : j = n
    · rwa [h]
    exact a j (by omega)

set_option maxHeartbeats 12000000 in
theorem checks {β : ℝ} (hw : o.narrow β p q) (g : o.GapAt p q t m) :
    o.Checks p t m := by
  have d1 (i : ℕ) := (o.step_DB i 0).1
  have d2 (i : ℕ) := (o.step_DB i 1).1
  have d3 (i : ℕ) := (o.step_DB i 2).1
  have b1 (i : ℕ) := (o.step_DB i 0).2
  have b2 (i : ℕ) := (o.step_DB i 1).2
  have b3 (i : ℕ) := (o.step_DB i 2).2
  have e1 (P : ℕ → Prop) : (∀ j < 1, P j) ↔ P 0 := by simp
  have e2 (P : ℕ → Prop) : (∀ j < 2, P j) ↔ (∀ j < 1, P j) ∧ P 1 := fa P 1
  have e3 (P : ℕ → Prop) : (∀ j < 3, P j) ↔ (∀ j < 2, P j) ∧ P 2 := fa P 2
  norm_num only [Nat.reduceAdd] at d1 d2 d3 b1 b2 b3
  have h := g.pos
  have l := g.short
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl
  · have a := (o.same g.left 1).mp g.right
    simp only [o.c1] at a
    rcases o.bit (t+p+p) with c|c <;>
      norm_num [Checks,e1,avg,diff,floorZ,sum_range_succ,d1,b1,a.1,a.2,c]
  · simp only [Checks,e2,e1]
    have h := o.two_count g
    have a := o.words2 t h
    have b := o.words2 (t+p) ((o.atRow g (.inr (.inl rfl))).trans h)
    have c := o.words2 (t+p+p) ((o.atRow g (.inr (.inr rfl))).trans h)
    rcases a with ⟨a,x⟩|⟨a,x⟩ <;> rcases b with ⟨b,y⟩|⟨b,y⟩ <;>
      rcases c with ⟨c,z⟩|⟨c,z⟩ <;>
      norm_num [avg,diff,floorZ,sum_range_succ,d1,d2,b1,b2,a,b,c,x,y,z]
  · simp only [Checks,e3,e2,e1]
    have h := o.three_count hw g
    have a := o.words3 t h
    have b := o.words3 (t+p) ((o.atRow g (.inr (.inl rfl))).trans h)
    have c := o.words3 (t+p+p) ((o.atRow g (.inr (.inr rfl))).trans h)
    rcases a with ⟨a,x,u⟩|⟨a,x,u⟩|⟨a,x,u⟩ <;>
      rcases b with ⟨b,y,v⟩|⟨b,y,v⟩|⟨b,y,v⟩ <;>
      rcases c with ⟨c,z,w⟩|⟨c,z,w⟩|⟨c,z,w⟩ <;>
      norm_num [avg,diff,floorZ,sum_range_succ,d1,d2,d3,b1,b2,b3,a,b,c,x,y,z,u,v,w]

end
end Collatz.G2LogE2.Orbit
