import CollatzLean.G2LogE2Table

/-! # G2：短块传递与窄带排除 -/
namespace Collatz.G2LogE2.Orbit
open Finset Real
noncomputable section
variable {S : ℕ} (o : Orbit S) {p q t m : ℕ}

def Separated (p q : ℕ) : Prop :=
  ∀ i, o.critical p q i → o.z p q i ≠ 0 →
    o.floorZ p i ≤ |o.z p q i| ∧ |o.z p q i| ≠ 10/9

theorem floor_one (p i : ℕ) : 1 ≤ o.floorZ p i := by unfold floorZ; split <;> norm_num

theorem transfer {β σ C : ℝ} (hw : o.narrow β p q) (hS : 3 ≤ S)
    (hC : C ≤ 15/23 * exp (-o.gap-2*|shift p q|))
    (sep : o.Separated p q) (hs : σ = 1 ∨ σ = -1) : o.Transfers p q σ C := by
  intro t m g hz
  obtain ⟨bound,exc,_,per,total⟩ := o.checks hw g
  have ab (x : ℝ) : |σ*x| = |x| := by rcases hs with h|h <;> simp [h]
  have absz : |o.z p q t| = σ*o.z p q t := by
    rw [← ab, abs_of_nonneg (by linarith : 0 ≤ σ * o.z p q t)]
  have nz : o.z p q t ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  obtain ⟨floor,avoid⟩ := sep t g.left nz
  rw [absz] at floor
  constructor
  · have e := o.z_slide g.left m
    have ne : o.z p q (t+m) ≠ 0 := by
      intro h
      rw [h,mul_zero] at e
      rw [show diff o.B p t m = -o.z p q t by linarith only [e], abs_neg] at exc
      rcases exc with a|a
      · linarith
      · exact avoid a
    have endpt := (o.floor_one p (t+m)).trans (sep _ g.right ne).1
    rw [← ab] at endpt
    rcases le_abs.mp endpt with h|h
    · exact h
    · have e' : o.D t m * (σ * o.z p q (t+m)) =
          σ * o.z p q t + σ * diff o.B p t m := by rw [mul_left_comm,e,mul_add]
      rw [← ab] at bound
      have aux := mul_le_mul_of_nonneg_left h (o.dpos t m).le
      linarith only [aux,e',hz,(abs_lt.mp bound).1]
  · apply o.table_cost g hS hC
    constructor
    · intro j hj
      have b := per j hj
      rw [← ab] at b
      rw [mul_add]
      linarith only [floor,(abs_le.mp b).1]
    · simp only [mul_add, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, ← mul_sum]
      have b := (neg_le_abs (σ * ∑ j ∈ range m, diff o.B p t j))
      rw [ab] at b
      linarith only [total,b,mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg m)]

theorem nonzero {β : ℝ} (hw : o.narrow β p q) (hb : 3*β ≤ 2) (hS : 3 ≤ S)
    (primitive : ∃ i, o.w i ≠ o.w (i+p)) :
    ∃ i, o.critical p q i ∧ o.z p q i ≠ 0 := by
  by_contra hn
  have zero (i : ℕ) (hi : o.critical p q i) : o.z p q i = 0 := by
    by_contra ne
    exact hn ⟨i,hi,ne⟩
  have aux (i : ℕ) (hi : o.critical p q i) (j : ℕ)
      (last : ∀ d, 0 < d → d ≤ j → ¬o.critical p q (i+d)) :
      o.w (i+j) = o.w (i+j+p) := by
    obtain ⟨m,g⟩ := o.nextGap hw hb hi
    have le : j < m := lt_of_not_ge (fun h => last m g.pos h g.right)
    have e := o.z_slide hi m
    rw [zero _ g.right, zero _ hi, mul_zero, zero_add] at e
    rw [Nat.add_right_comm i j p]
    exact (o.checks hw g).2.2.1 e.symm j le
  obtain ⟨i,ne⟩ := primitive
  let t := i+S-2
  have eq : o.w (t+2) = o.w (t+2+p) := by
    by_cases h : o.critical p q (t+2)
    · exact aux _ h 0 (by intro d a b; omega)
    by_cases k : o.critical p q (t+1)
    · apply aux (t+1) k 1
      intro d a b
      rwa [show d = 1 by omega]
    have c := o.three hw hb t
    apply aux t (c.resolve_right (not_or.mpr ⟨k,h⟩)) 2
    intro d a b
    rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl <;> assumption
  rw [show t+2 = i+S by unfold t; omega,Nat.add_right_comm i S p,o.repeatBit,o.repeatBit] at eq
  exact ne eq

theorem narrow_capture {β U : ℝ} (hw : o.narrow β p q) (hb : 3*β ≤ 2)
    (hS : 3 ≤ S) (hp : p ≤ S) (primitive : ∃ i, o.w i ≠ o.w (i+p))
    (hl : -U ≤ shift p q) (hu : shift p q + o.gap ≤ U)
    (small : (S : ℝ)*(exp U-1)^2 < (15/23 * exp (-o.gap-2*|shift p q|))*(4*o.gap)) :
    ¬o.Separated p q := by
  intro sep
  obtain ⟨t,ht,ne⟩ := o.nonzero hw hb hS primitive
  have h := (o.floor_one p t).trans (sep t ht ne).1
  have aux (σ : ℝ) (hs : σ = 1 ∨ σ = -1) (hz : 1 ≤ σ * o.z p q t) : False :=
    o.no_chain hw hb hp hl hu (by positivity) hs small ht hz
      (o.transfer hw hS le_rfl sep hs)
  rcases le_abs.mp h with a|a
  · exact aux 1 (.inl rfl) (by simpa using a)
  · exact aux (-1) (.inr rfl) (by linarith)

theorem short_capture {β : ℝ} (hw : o.narrow β shortP shortQ) (hb : 3*β ≤ 2)
    (hs : S = period) (hr : o.count 0 S = ones)
    (primitive : ∃ i, o.w i ≠ o.w (i+shortP)) :
    ¬o.Separated shortP shortQ := by
  obtain ⟨U,l,u,h,c⟩ := o.short_cert (by rw [hs]; norm_num [period]) hr
  have pos : 0 ≤ 4*o.gap := by
    rw [← o.full 0]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => o.u_nonneg _)
  exact o.narrow_capture hw hb (by rw [hs]; decide) (by rw [hs]; decide) primitive l u
    (lt_of_lt_of_le h (mul_le_mul_of_nonneg_right c pos))

end
end Collatz.G2LogE2.Orbit
