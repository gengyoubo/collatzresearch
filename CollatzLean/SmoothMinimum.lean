import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Positivity

namespace Collatz
structure SmoothData (m : ℕ) [NeZero m] where
  a : Fin m → ℕ
  v3u : Fin m → ℕ
  v3w : Fin m → ℕ
  ha : ∀ i, 1 ≤ a i
  low : ∀ i, min (a i + v3u i) (v3w i) ≤ v3u (i+1)
  exactStep : ∀ i, v3w i < a i + v3u i → v3u (i+1) = v3w i

namespace SmoothData
variable {m : ℕ} [NeZero m] (c : SmoothData m)
def headVal (i : Fin m) := c.a i + c.v3u i
noncomputable def valleySmooth (i : Fin m) : ℕ := 2 ^ c.a i * 3 ^ c.v3u i
noncomputable def edgeSmooth (i : Fin m) : ℕ := 2 ^ c.a (i+1) * 3 ^ c.v3w i

/-- Either the edge predicts the next smooth part exactly,
or both candidates strictly exceed the current smooth part. -/
theorem smooth_dichotomy (i : Fin m) :
    c.valleySmooth (i+1) = c.edgeSmooth i ∨
    (c.valleySmooth i < c.valleySmooth (i+1) ∧ c.valleySmooth i < c.edgeSmooth i) := by
  rcases lt_or_ge (c.v3w i) (c.headVal i) with h | h
  · left
    have he : c.v3u (i+1) = c.v3w i := c.exactStep i h
    simp only [valleySmooth, edgeSmooth, he]
  right
  have hn : min (c.headVal i) (c.v3w i) ≤ c.v3u (i+1) := c.low i
  rw [min_eq_left h] at hn
  have aux (k : ℕ) (hk : c.headVal i ≤ k) :
      c.valleySmooth i < 2 ^ c.a (i+1) * 3 ^ k := by
    calc
      c.valleySmooth i ≤ 3 ^ c.headVal i := by
        unfold valleySmooth headVal
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
      _ < 2 ^ c.a (i+1) * 3 ^ k := by
        have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (c.ha (i+1))
        exact lt_mul_of_one_lt_left (by positivity) (by omega)
  exact ⟨aux _ hn, aux _ h⟩

theorem smooth_minimum :
    Finset.univ.inf' Finset.univ_nonempty c.valleySmooth =
    Finset.univ.inf' Finset.univ_nonempty c.edgeSmooth := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c.valleySmooth
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    rcases c.smooth_dichotomy i with he | he
    · rw [← he]
      exact Finset.inf'_le _ (Finset.mem_univ _)
    · exact le_trans (Finset.inf'_le _ (Finset.mem_univ i)) he.2.le
  · have hm := Finset.inf'_le c.valleySmooth (Finset.mem_univ (j-1))
    rw [hj] at hm ⊢
    have hd := c.smooth_dichotomy (j-1)
    rw [sub_add_cancel] at hd
    rw [hd.resolve_right (fun h => (not_lt_of_ge hm) h.1)]
    exact Finset.inf'_le _ (Finset.mem_univ _)

end SmoothData
end Collatz
