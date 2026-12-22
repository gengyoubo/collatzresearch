import CollatzLean.G2TripleDot
import CollatzLean.G2Stage4Logs

/-! 反例 1^15 0^9。按有向起点 t 和两个切口 i,j 枚举全部三块。 -/
namespace Collatz.TripleDot.CutTest
open Real

def word (t k : ℕ) := decide ((t+k)%24 < 15)

theorem primitive : WordPrimitive (word 0) 24 := by
  intro q hq h
  by_cases h₁ : q < 15
  · refine ⟨15-q, by omega, ?_⟩
    have e : (15-q+q)%24 = 15 := by omega
    have hlt : (15-q)%24 < 15 := by omega
    simp [word,e,hlt]
  · refine ⟨0, by omega, ?_⟩
    simp [word, Nat.mod_eq_of_lt h, h₁]

theorem parameters :
    wOdd (word 0) 24 = 15 ∧ wRem (word 0) 24 = 14316139 ∧
    3^15 < (2:ℕ)^24 ∧ Nat.gcd 14316139 (2^24 - 3^15) = 1 := by decide +kernel

theorem stage_four : 3 < 15 * cycleDefect 24 15 ∧ cycleDefect 24 15 < 1/2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  constructor
  · apply (mul_lt_mul_iff_left₀ hp).mp
    rw [mul_assoc, cycleDefect_mul_log]
    norm_num
    linarith [log_two_gt_d9,log_three_lt_d9]
  · apply (mul_lt_mul_iff_left₀ hp).mp
    rw [cycleDefect_mul_log]
    norm_num
    linarith [log_two_lt_d9,log_three_gt_d9]

/-- A,B 是使三个指数非负的最小平移量。 -/
def score (t i j : ℕ) : ℤ :=
  let h := wOdd (word t) i
  let k := wOdd (word t) j
  let A := max (8-i) (16-j)
  let B := max (h-5) (k-10)
  let u : ℤ := 2^A * 3^(B+5-h) * wRem (word t) i
  let v : ℤ := 2^(A+i-8) * 3^(B+10-k) * wRem (word (t+i)) (j-i)
  let w : ℤ := 2^(A+j-16) * 3^B * wRem (word (t+j)) (24-j)
  L 243 256 u v w

theorem attained : score 6 6 20 = -294484 ∧ H 243 256 = 186793 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_cuts : ∀ t : ℕ, t < 24 → ∀ i : ℕ, i < 23 → ∀ j : ℕ, j < 24 →
    0 < i → i < j → 294484 ≤ |score t i j| := by
  decide +kernel

theorem no_cut (t i j : ℕ) (ht : t < 24) (hi : 0 < i) (hj : i < j) (he : j < 24) :
    H 243 256 < |score t i j| := by
  rw [attained.2]
  exact lt_of_lt_of_le (by decide : (186793 : ℤ) < 294484) (all_cuts t ht i (by omega) j he hi hj)

end Collatz.TripleDot.CutTest

