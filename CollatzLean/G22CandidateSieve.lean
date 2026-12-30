import CollatzLean.Barina

/-! A finite descent certificate and a necessary strip for G2.2′.
The finite computation is carried out here. No external verification hypothesis. -/
namespace Collatz.G2Height.CandidateStrip

def below (x y : ℕ) : ℕ → Bool
  | 0 => decide (y < x)
  | k+1 => if y < x then true else below x (T y) k

theorem below_sound {x y k : ℕ} (h : below x y k = true) :
    ∃ i, T^[i] y < x := by
  induction k generalizing y with
  | zero => exact ⟨0, by simpa [below] using h⟩
  | succ k ih =>
    rw [below] at h
    split at h
    · exact ⟨0,by simpa⟩
    · obtain ⟨i,hi⟩ := ih h
      exact ⟨i+1, by rwa [Function.iterate_succ_apply]⟩

def slope (y d : ℕ) : ℕ := if y%2 = 0 then d else 3*d

theorem step (y d z : ℕ) :
    T (y + 2*(d*z)) = T y + slope y d * z := by
  unfold slope T
  split_ifs <;> (try rw [Nat.mul_assoc 3 d z]) <;> omega

/-- The whole progression x+m*z has the current image y+d*z. -/
def sieve (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x,m,y,_ => if B ≤ x then true else decide (B ≤ x+m) && below x y 600
  | k+1, x,m,y,d =>
    if B ≤ x ∨ (y < x ∧ d ≤ m) then true else
    sieve B k x (2*m) (T y) (slope y d) &&
    sieve B k (x+m) (2*m) (T (y+d)) (slope (y+d) d)

theorem sieve_sound {B k x m y d : ℕ} (h : sieve B k x m y d = true)
    (z : ℕ) (hz : x+m*z < B) : ∃ i, T^[i] (y+d*z) < x+m*z := by
  induction k generalizing x m y d z with
  | zero =>
    rw [sieve] at h
    split at h
    · omega
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have he : z = 0 := by
      by_contra! hne
      have := Nat.mul_le_mul_left m (show 1 ≤ z by omega)
      omega
    subst z
    simpa using below_sound h.2
  | succ k ih =>
    rw [sieve] at h
    split at h
    · have hd : d ≤ m := by omega
      have := Nat.mul_le_mul_right z hd
      exact ⟨0, by rw [Function.iterate_zero_apply]; omega⟩
    rw [Bool.and_eq_true] at h
    obtain ⟨u,hu⟩ : ∃ u, z = 2*u ∨ z = 2*u+1 := ⟨z/2,by omega⟩
    rcases hu with rfl|rfl
    · rw [show m*(2*u) = 2*m*u by ring] at hz ⊢
      obtain ⟨i,hi⟩ := ih h.1 u hz
      exact ⟨i+1, by rw [Function.iterate_succ_apply, show d*(2*u) = 2*(d*u) by ring, step]; exact hi⟩
    · rw [show x+m*(2*u+1) = x+m+2*m*u by ring] at hz ⊢
      obtain ⟨i,hi⟩ := ih h.2 u hz
      exact ⟨i+1, by rw [Function.iterate_succ_apply,
        show y+d*(2*u+1) = y+d+2*(d*u) by ring, step]; exact hi⟩

def bound : ℕ := 2^25

theorem checked : sieve bound 25 2 1 2 1 = true := by native_decide

theorem verified : BarinaVerified bound := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hn'
    by_cases h : n = 1
    · exact ⟨0,h⟩
    have he : 2+1*(n-2) = n := by omega
    obtain ⟨i,hi⟩ := sieve_sound checked (n-2) (by rwa [he])
    rw [he] at hi
    obtain ⟨k,hk⟩ := ih _ hi (T_iter_pos hn i) (hi.trans hn')
    exact ⟨k+i,by rwa [Function.iterate_add_apply]⟩

end Collatz.G2Height.CandidateStrip
