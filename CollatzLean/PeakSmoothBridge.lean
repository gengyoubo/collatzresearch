import CollatzLean.MultiPeakValuation
import CollatzLean.SmoothMinimum

namespace Collatz.PeakCycle
variable {m : ℕ} [NeZero m] (c : PeakCycle m)

noncomputable def smoothData : SmoothData m where
  a := c.a
  v3u := c.v3u
  v3w := c.v3w
  ha := c.ha
  low := c.v3_u_succ_ge_min
  exactStep := c.v3_u_succ_of_lt

theorem valley_min_eq_edge_min :
    Finset.univ.inf' Finset.univ_nonempty ((fun i => 2 ^ c.a i * 3 ^ c.v3u i) : Fin m → ℕ) =
    Finset.univ.inf' Finset.univ_nonempty ((fun i => 2 ^ c.a (i+1) * 3 ^ c.v3w i) : Fin m → ℕ) :=
  c.smoothData.smooth_minimum

end Collatz.PeakCycle

