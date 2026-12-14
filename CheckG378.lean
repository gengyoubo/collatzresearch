import CollatzLean.G3Primes

/-! 先执行 lake build CollatzLean.G3Primes，再执行 lake env lean CheckG378.lean。
    打印原命题、条件定理的类型和证明依赖。 -/
open Collatz
#print Collatz.G3
#print Collatz.G7
#print Collatz.G8
#check G378.of_radical_and_floor
#check G7.Overlap.orbit_overlap
#check G8.Jets.three_cut_dvd

#print axioms G3Marked.radical_to_window
#print axioms G3Marked.sum_windows
#print axioms G3Marked.G3_of_windows
#print axioms G7.Overlap.common_dvd_pairs
#print axioms G7.Overlap.orbit_overlap
#print axioms G8.Jets.three_cut
#print axioms G8.Jets.three_cut_dvd
#print axioms G378.goals_iff_G3
#print axioms G378.goals_iff_G7
#print axioms G378.goals_iff_G8
#print axioms G378.of_radical_and_floor
#print axioms G378.goals_iff_floor

#print Collatz.G3_2
#check G3_2.iff_uniform
#print axioms G3_2.iff_excessFloor
#print axioms G3_2.limit_top_iff
#print axioms G3_2.iff_G3
#print axioms G3_2.goals
#print axioms G3_2.limit_zero

#print axioms G3Primes.cycle_lower
#print axioms G3Primes.gap
#print axioms G3Primes.single_small
#print axioms G3Primes.all_small_of_window
