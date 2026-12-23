import CollatzLean.G2LogE2Affine

/-! # G2：临界短块的分类 -/
namespace Collatz.G2LogE2.Orbit
open Finset Real
noncomputable section
variable {S : ℕ} (o : Orbit S) {p q t m : ℕ}

theorem same (h : o.critical p q t) (j : ℕ) :
    o.critical p q (t+j) ↔ o.count t j = o.count (t+p) j ∧
      o.count (t+p) j = o.count (t+p+p) j := by
  unfold critical
  rw [Nat.add_right_comm t j p, o.count_slide t p j, o.count_slide (t+p) p j, h.1, h.2]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def Row (p t i : ℕ) : Prop := i = t ∨ i = t+p ∨ i = t+p+p

theorem spread {β : ℝ} (hw : o.narrow β p q) (ht : o.critical p q t)
    {i k : ℕ} (a : Row p t i) (b : Row p t k) :
    o.count i 1 - o.count k 2 < 1 := by
  obtain ⟨L,W,hW,bd⟩ := hw
  let η : ℝ := q-β*p
  have row (r : ℕ) (hr : Row p t r) : ∃ d : ℝ, o.height β r = o.height β t + d ∧
      (d = 0 ∨ d = η ∨ d = 2*η) := by
    rcases hr with rfl|rfl|rfl
    · exact ⟨0,by ring,.inl rfl⟩
    · refine ⟨η,?_,.inr (.inl rfl)⟩
      unfold height η
      rw [o.count_add,ht.1]; push_cast; ring
    · refine ⟨2*η,?_,.inr (.inr rfl)⟩
      unfold height η
      rw [o.count_add,o.count_add,ht.1,ht.2]; push_cast; ring
  obtain ⟨d,hd,h⟩ := row i a
  obtain ⟨e,he,h'⟩ := row k b
  have l : e-d ≤ 2*|η| := by
    rcases h with rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl <;>
      linarith only [le_abs_self η, neg_le_abs η, abs_nonneg η]
  have u := (bd (i+1)).2
  have v := (bd (k+2)).1
  unfold height at u v hd he
  rw [o.count_add] at u v
  push_cast at u v
  change W+2*|η| < 1+β at hW
  linarith only [hW,l,u,v,hd,he]

theorem cs (i j : ℕ) : o.count i (j+1) = o.count i j + o.w (i+j) := sum_range_succ _ _
@[simp] theorem c1 (i : ℕ) : o.count i 1 = o.w i := by simp [count]

theorem atRow (g : o.GapAt p q t m) {i : ℕ} (hi : Row p t i) :
    o.count i m = o.count t m := by
  have e := (o.same g.left m).mp g.right
  rcases hi with rfl|rfl|rfl <;> simp [e.1,e.2]

theorem hasBit {j : ℕ} (g : o.GapAt p q t (j+1)) (hj : 0 < j) (b : ℝ)
    (hb : b = 0 ∨ b = 1) (i : ℕ) (hi : i = 0 ∨ i = j) :
    ∃ r, Row p t r ∧ o.w (r+i) = b := by
  by_contra hn
  have h (r : ℕ) (hr : Row p t r) : o.w (r+i) = 1-b := by
    have he : o.w (r+i) ≠ b := fun he => hn ⟨r,hr,he⟩
    rcases hb with e|e <;> rcases o.bit (r+i) with f|f <;> first | exact (he (f.trans e.symm)).elim | linarith only [e,f]
  have a := h t (.inl rfl)
  have b' := h (t+p) (.inr (.inl rfl))
  have c := h (t+p+p) (.inr (.inr rfl))
  rcases hi with rfl|rfl
  · apply g.first 1 (by omega) (by omega)
    rw [o.same g.left]
    simp only [Nat.add_zero] at a b' c
    simp [a,b',c]
  · apply g.first i hj (by omega)
    rw [o.same g.left]
    have e := (o.same g.left (i+1)).mp g.right
    simp only [o.cs,a,b',c] at e
    simpa using e

theorem two_count (g : o.GapAt p q t 2) : o.count t 2 = 1 := by
  obtain ⟨i,hi,a⟩ := o.hasBit (j:=1) g (by decide) 1 (.inr rfl) 0 (.inl rfl)
  obtain ⟨k,hk,b⟩ := o.hasBit (j:=1) g (by decide) 0 (.inl rfl) 0 (.inl rfl)
  have u := o.atRow g hi
  have v := o.atRow g hk
  rw [o.cs _ 1,o.c1] at u v
  simp only [Nat.add_zero] at a b
  rcases o.bit (i+1) with h|h <;> rcases o.bit (k+1) with e|e <;> linarith

theorem three_count {β : ℝ} (hw : o.narrow β p q) (g : o.GapAt p q t 3) :
    o.count t 3 = 2 := by
  obtain ⟨i,hi,a⟩ := o.hasBit (j:=2) g (by decide) 1 (.inr rfl) 0 (.inl rfl)
  obtain ⟨k,hk,b⟩ := o.hasBit (j:=2) g (by decide) 0 (.inl rfl) 0 (.inl rfl)
  obtain ⟨l,hl,c⟩ := o.hasBit (j:=2) g (by decide) 1 (.inr rfl) 2 (.inr rfl)
  have h := o.spread hw g.left hi hl
  rw [o.c1] at h
  simp only [Nat.add_zero] at a b
  have v := o.atRow g hk
  have u := o.atRow g hl
  rw [o.cs _ 2,o.cs _ 1,o.c1,b] at v
  rw [o.cs _ 2,c] at u
  rcases o.bit (k+1) with d|d <;> rcases o.bit (k+2) with e|e <;> linarith

theorem words2 (i : ℕ) (h : o.count i 2 = 1) :
    (o.w i = 0 ∧ o.w (i+1) = 1) ∨ (o.w i = 1 ∧ o.w (i+1) = 0) := by
  rw [o.cs _ 1,o.c1] at h
  rcases o.bit i with a|a <;> simp [a] at * <;> linarith

theorem words3 (i : ℕ) (h : o.count i 3 = 2) :
    (o.w i = 0 ∧ o.w (i+1) = 1 ∧ o.w (i+2) = 1) ∨
    (o.w i = 1 ∧ o.w (i+1) = 0 ∧ o.w (i+2) = 1) ∨
    (o.w i = 1 ∧ o.w (i+1) = 1 ∧ o.w (i+2) = 0) := by
  rw [o.cs _ 2,o.cs _ 1,o.c1] at h
  rcases o.bit i with a|a <;> rcases o.bit (i+1) with b|b <;>
    rcases o.bit (i+2) with c|c <;> first | solve | norm_num [a,b,c] | norm_num [a,b,c] at h

end
end Collatz.G2LogE2.Orbit
