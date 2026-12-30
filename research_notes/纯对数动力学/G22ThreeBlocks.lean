import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Three consecutive blocks. The entropy bounds and the Subspace Theorem
are not assumptions hidden in these algebraic lemmas. -/
namespace Collatz.ThreeBlocks

/-- q = 3^u, P = 3^v, N = 2^b.  The signed quotient h is fixed by U
modulo q. R is the predicted dyadic residue from W. -/
theorem split {q P N x C R h d m k t : ℤ}
    (hx : x = q*d + N^2*h)
    (hy : P*x + C = N*(R + N*t))
    (hm : m*q*P = 1 + N^2*k) :
    d = -m*C + N*(m*R) + N^2*(m*(t-P*h)-k*d) := by
  linear_combination m * hy - m*P * hx - d * hm

/-- Upper binary block after a signed Euclidean division of -m*C. -/
theorem digit {q P N x C R h d m k t r B : ℤ}
    (hx : x = q*d + N^2*h)
    (hy : P*x + C = N*(R + N*t))
    (hm : m*q*P = 1 + N^2*k)
    (hc : -m*C = N*B+r) (hr : 0 ≤ r) (hr' : r < N)
    (hq : 0 < q) :
    ∃ j : ℤ, q*N*(B+m*R+N*j) ≤ x-N^2*h ∧
      x-N^2*h < q*N*(B+m*R+N*j+1) := by
  have hs := split hx hy hm
  refine ⟨m*(t-P*h)-k*d, ?_⟩
  rw [hc] at hs
  have he : x-N^2*h = q*N*(B+m*R+N*(m*(t-P*h)-k*d))+q*r := by
    linear_combination hx + q * hs
  rw [he]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hq.le hr)
  · linarith only [mul_lt_mul_of_pos_left hr' hq]

/-- Two points in a single middle bin produce a short lattice vector. -/
theorem collision {a N m C D k t r s : ℤ}
    (hm : m*a = 1+N^2*k) (he : -m*C-(-m*D) = r-s+N^2*t) :
    a*(r-s)+(C-D) = N^2*(k*(D-C)-a*t) := by
  linear_combination (D-C) * hm - a * he

/-- Rational slack used to exclude the proposed exponent. -/
theorem slack {a b : ℝ}
    (hs : 3.1*a^2+b^2 = 5.2)
    (h : 0.046 ≤ 2.512*(0.42*0.02*a + 1.4*0.0004)
      + 0.968*(0.6*0.02*b) + 3.2*0.0004 + 1.07*(0.0004*b^2)) : False := by
  have h1 : b^2 ≤ 5.2 := by linarith only [hs, sq_nonneg a]
  have h2 : (2.512*0.42*a + 0.968*0.6*b)^2 < (1.91:ℝ)^2 := by
    linarith only [hs, sq_nonneg (3.1*0.968*0.6*a - 2.512*0.42*b)]
  have h3 : 1.91 < 2.512*0.42*a + 0.968*0.6*b := by linarith only [h,h1]
  linarith only [h2, mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1.91) h3]

end Collatz.ThreeBlocks
