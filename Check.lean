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
#print axioms affW_append
#print axioms wRem_adjacent_swap
#print axioms affW_injective
#print axioms rot_identity_int
#print axioms G_rot
#print axioms word_determined
#print axioms steiner_of_G6
#print axioms steiner_iff
#print axioms steiner_small
#print axioms spacing_two
#print axioms spacing_three
#print axioms spacing_bound
#print axioms cycle_spacing
#print axioms height_discrepancy_of_steps
#print axioms cycle_height_discrepancy
#print axioms cycle_height_bound
#print axioms cycle_spacing_min_bound
#print axioms periodic_of_shift_parity
#print axioms G_rotN
#print axioms gcd_D_wRem_adjacent_swap
#print axioms G_coprime_adjacent_swap
#print axioms swap_of_integer_G_one
#print axioms G_eq_one_of_adjacent_swap_rot
#print axioms mechanical_word_wOdd
#print axioms mechanical_word_G_one
#print axioms mechanical_word_no_cycle
#print axioms mechanical_word_repeat
#print axioms wRem_repeat
#print axioms wD_repeat
#print axioms mechanical_word_G_exact
#print axioms mechanical_word_only_trivial
#print axioms wRem_double_swap
#print axioms rotation_double_swap_bound
#print axioms G_le_of_pair
#print axioms not_cycle_of_pair
#print axioms not_cycle_of_combo
#print axioms den_rotN
#print axioms den_eq_one_iff
#print axioms cycle_min_bound
#print axioms cycle_len_le
#print axioms cycle_log_bound
#print axioms cycle_local_repeat_lt_threshold
#print axioms cycle_local_score_lt_threshold
#print axioms cycle_rotation_numerator
#print axioms cycle_rotation_gap_val
#print axioms cycle_arithmetic_repeat_lt_threshold
#print axioms cycle_local_repeat_le_arithmetic
#print axioms mechanical_word_close_rotation
#print axioms cyclic_swap_lost_windows_le
#print axioms near_mechanical_shared_window
#print axioms near_mechanical_shared_window_repeated
#print axioms near_mechanical_width
#print axioms near_mechanical_local_repeat
#print axioms near_mechanical_cycle_necessary
#print axioms near_mechanical_cycle_linear_log
#print axioms near_mechanical_cycle_length_bounded
#print axioms near_mechanical_cycle_length_lt_dyadic
#print axioms near_mechanical_finite_verification
#print axioms near_mechanical_one_swap_only_trivial
#print axioms g61_single_swap65
#print axioms cycle_min_rhin
#print axioms bounded_j_of_rhin_G6F
