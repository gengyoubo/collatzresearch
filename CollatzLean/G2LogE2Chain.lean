import CollatzLean.G2LogE2Band
import CollatzLean.G2LogE2Cert

/-! # G2：从短临界间隔到全周期排除 -/
namespace Collatz.G2LogE2.Orbit
open Finset Real
noncomputable section
variable {S : ℕ} (o : Orbit S) {p q : ℕ}

structure GapAt (p q t m : ℕ) : Prop where
  left : o.critical p q t
  right : o.critical p q (t+m)
  pos : 0 < m
  short : m ≤ 3
  first : ∀ j, 0 < j → j < m → ¬o.critical p q (t+j)

theorem nextGap {β : ℝ} (hw : o.narrow β p q) (hb : 3*β ≤ 2)
    {t : ℕ} (ht : o.critical p q t) : ∃ m, o.GapAt p q t m := by
  by_cases a : o.critical p q (t+1)
  · exact ⟨1,ht,a,by decide,by decide,by intro j hj h; omega⟩
  by_cases b : o.critical p q (t+2)
  · refine ⟨2,ht,b,by decide,by decide,?_⟩
    intro j hj h
    rwa [show j = 1 by omega]
  have c : o.critical p q (t+3) := ((o.three hw hb (t+1)).resolve_left a).resolve_left b
  refine ⟨3,ht,c,by decide,by decide,?_⟩
  intro j hj h
  rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl <;> assumption

theorem count_periodic (t p : ℕ) : o.count (t+S) p = o.count t p := by
  simp only [count, Nat.add_right_comm t S, o.repeatBit]

theorem z_periodic (t p q : ℕ) : o.z p q (t+S) = o.z p q t := by
  unfold z r
  rw [Nat.add_right_comm t S p, Nat.add_right_comm (t+p) S p]
  simp only [o.count_periodic, o.periodic]

def cost (p q : ℕ) (σ C : ℝ) (t : ℕ) :=
  σ * (o.z p q t / o.x t) - C * o.mass p t

/-- The discrete local obligation, only at first returns of lengths 1,2,3. -/
def Transfers (p q : ℕ) (σ C : ℝ) : Prop :=
  ∀ t m, o.GapAt p q t m → 1 ≤ σ * o.z p q t →
    1 ≤ σ * o.z p q (t+m) ∧ 0 ≤ block (o.cost p q σ C) t m

theorem chain {β σ C : ℝ} (hw : o.narrow β p q) (hb : 3*β ≤ 2)
    (tr : o.Transfers p q σ C) (n t : ℕ) (ht : o.critical p q t)
    (hz : 1 ≤ σ * o.z p q t) (he : o.critical p q (t+n)) :
    0 ≤ block (o.cost p q σ C) t n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, block]
    obtain ⟨m,g⟩ := o.nextGap hw hb ht
    have le : m ≤ n := le_of_not_gt fun h => g.first n (by omega) h he
    obtain ⟨h₁,h₂⟩ := tr t m g hz
    have e := ih (n-m) (by have := g.pos; omega) (t+m) g.right h₁
      (by rwa [show t+m+(n-m) = t+n by omega])
    have eq (f : ℕ → ℝ) : block f t n = block f t m + block f (t+m) (n-m) := by
      unfold block
      have a := sum_range_add (fun i => f (t+i)) m (n-m)
      rw [Nat.add_sub_of_le le] at a
      simpa only [Nat.add_assoc] using a
    rw [eq]
    exact add_nonneg h₂ e

theorem no_chain {β U σ C : ℝ} (hw : o.narrow β p q) (hb : 3*β ≤ 2)
    (hp : p ≤ S) (hl : -U ≤ shift p q) (hu : shift p q + o.gap ≤ U)
    (hc : 0 ≤ C) (hs : σ = 1 ∨ σ = -1)
    (small : (S : ℝ)*(exp U-1)^2 < C*(4*o.gap))
    {t : ℕ} (ht : o.critical p q t) (hz : 1 ≤ σ * o.z p q t)
    (tr : o.Transfers p q σ C) : False := by
  have h := o.chain hw hb tr S t ht hz (by
    simpa only [critical, Nat.add_right_comm t S p, o.count_periodic] using ht)
  have per (i : ℕ) : o.cost p q σ C (i+S) = o.cost p q σ C i := by
    unfold cost mass
    rw [Nat.add_right_comm i S p, Nat.add_right_comm (i+p) S p]
    simp only [o.periodic, o.z_periodic]
  unfold block at h
  simp_rw [Nat.add_comm t] at h
  rw [rotate _ per t] at h
  unfold cost at h
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, o.mass_sum] at h
  have lo := mul_le_mul_of_nonneg_left o.reciprocal hc
  have hi := abs_le.mp (o.sum_upper hp hl hu)
  rcases hs with rfl|rfl <;> linarith

end
end Collatz.G2LogE2.Orbit
