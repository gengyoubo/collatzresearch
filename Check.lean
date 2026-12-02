import CollatzLean

/-!
检查：列出每个主要定理用到的公理。
只出现 `propext`、`Classical.choice`、`Quot.sound`（Lean/Mathlib 的标准公理）就说明证明完整；
如果某个证明里有 `sorry`，这里会显示 `sorryAx`。
运行：lake env lean Check.lean
-/

open Collatz

#print axioms CollatzTest.sqrt_two_irrational
#print axioms lemma_1_1
#print axioms conjecture_iff_stopsBelow
#print axioms k_step
#print axioms terras_bijective
#print axioms cor_2_3
#print axioms lemma_2_4
#print axioms lemma_2_5
#print axioms lemma_2_6_ii
#print axioms prop_3_1_ii
#print axioms prop_3_3
#print axioms prop_3_4
#print axioms noCycle_and_noDiv_iff_conjecture
#print axioms cycle_equation
#print axioms cycle_pow_lt
#print axioms prop_5_1
#print axioms inTree_iff
#print axioms G1_iff
#print axioms G2_and_G3_iff
#print axioms G3_of_G4
#print axioms G5_iff
#print axioms G2_of_G6
#print axioms boehm_sontacchi
#print axioms periodic_iff_word
#print axioms G6_iff_G2
