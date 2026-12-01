import Theorem1
import Theorem2
import Theorem3
import Theorem4
import Theorem5
import Theorem6
import Designs
import Remarks

/-!
Prints the statement of every theorem of the top-level files (and of `Remarks/UpTo400.lean`) and the axioms
it depends on:  `lake env lean Check.lean > check_output.txt`.  The only axioms that may appear are the
three standard ones of Lean: `propext`, `Classical.choice` and `Quot.sound`.
-/

-- Theorem1.lean
#check @OLH.cols_le_pred
#print axioms OLH.cols_le_pred
#check @OLH.reduction_lemma
#print axioms OLH.reduction_lemma
#check @OLH.theorem1_a
#print axioms OLH.theorem1_a
#check @OLH.theorem1_a_sum_of_two_squares
#print axioms OLH.theorem1_a_sum_of_two_squares
#check @OLH.theorem1_a_equivalent
#print axioms OLH.theorem1_a_equivalent
#check @OLH.theorem1_a_mod_twelve
#print axioms OLH.theorem1_a_mod_twelve
#check @OLH.theorem1_b
#print axioms OLH.theorem1_b

-- Theorem2.lean
#check @OLH.proposition1
#print axioms OLH.proposition1
#check @OLH.proposition2
#print axioms OLH.proposition2
#check @OLH.theorem2_a
#print axioms OLH.theorem2_a
#check @OLH.theorem2_b
#print axioms OLH.theorem2_b

-- Theorem3.lean
#check @OLH.proposition3_levels
#print axioms OLH.proposition3_levels
#check @OLH.proposition3_inner_product
#print axioms OLH.proposition3_inner_product
#check @OLH.proposition4_step
#print axioms OLH.proposition4_step
#check @OLH.proposition4
#print axioms OLH.proposition4
#check @OLH.theorem3_a
#print axioms OLH.theorem3_a
#check @OLH.theorem3_b
#print axioms OLH.theorem3_b
#check @OLH.theorem3_b_sqrt
#print axioms OLH.theorem3_b_sqrt
#check @OLH.theorem3_c
#print axioms OLH.theorem3_c
#check @OLH.theorem3_c_plus_one
#print axioms OLH.theorem3_c_plus_one

-- Theorem4.lean
#check @OLH.lemma1
#print axioms OLH.lemma1
#check @OLH.lemma2
#print axioms OLH.lemma2
#check @OLH.lemma3
#print axioms OLH.lemma3
#check @OLH.lemma4
#print axioms OLH.lemma4
#check @OLH.theorem4_a
#print axioms OLH.theorem4_a
#check @OLH.theorem4_b
#print axioms OLH.theorem4_b
#check @OLH.theorem4_c
#print axioms OLH.theorem4_c

-- Theorem5.lean
#check @OLH.theorem5_bound
#print axioms OLH.theorem5_bound
#check @OLH.theorem5_classes
#print axioms OLH.theorem5_classes
#check @OLH.theorem5_equality
#print axioms OLH.theorem5_equality
#check @OLH.corollary1
#print axioms OLH.corollary1
#check @OLH.corollary1_sub_four
#print axioms OLH.corollary1_sub_four
#check @OLH.corollary1_52_48
#print axioms OLH.corollary1_52_48

-- Theorem6.lean
#check @OLH.theorem6
#print axioms OLH.theorem6
#check @OLH.theorem6_attains
#print axioms OLH.theorem6_attains
#check @OLH.theorem6_columns
#print axioms OLH.theorem6_columns
#check @OLH.theorem6_run_sizes
#print axioms OLH.theorem6_run_sizes
#check @OLH.theorem6_52
#print axioms OLH.theorem6_52
#check @OLH.theorem6_mod_p
#print axioms OLH.theorem6_mod_p
#check @OLH.shadow_of_simplex
#print axioms OLH.shadow_of_simplex

-- Theorem6/General.lean (not in the paper)
#check @OLHDist.odd_vector
#print axioms OLHDist.odd_vector
#check @OLHDist.odd_vector_olh
#print axioms OLHDist.odd_vector_olh
#check @OLHDist.odd_vector_28
#print axioms OLHDist.odd_vector_28
#check @OLHDist.two_classes_or_long_run_28
#print axioms OLHDist.two_classes_or_long_run_28

-- Theorem6/OddRuns.lean (not in the paper)
#check @OLHDist.vector_of_odd
#print axioms OLHDist.vector_of_odd
#check @OLHDist.vector_11
#print axioms OLHDist.vector_11

-- Designs.lean
#check @OLH.not_pow_two
#print axioms OLH.not_pow_two
#check @OLH.table2_designs
#print axioms OLH.table2_designs
#check @OLH.table2_upper_bounds
#print axioms OLH.table2_upper_bounds
#check @OLH.table2_known_values
#print axioms OLH.table2_known_values
#check @OLH.small_run_sizes
#print axioms OLH.small_run_sizes
#check @OLH.further_two_circulant
#print axioms OLH.further_two_circulant
#check @OLH.further_four_circulant
#print axioms OLH.further_four_circulant
#check @OLH.three_more_40
#print axioms OLH.three_more_40

-- Remarks/UpTo400.lean
#check @OLH.allowed400_eq
#print axioms OLH.allowed400_eq
#check @OLH.allowed400_length
#print axioms OLH.allowed400_length
#check @OLH.allowed400_sum_of_two_squares
#print axioms OLH.allowed400_sum_of_two_squares
#check @OLH.no_olh_upto_400
#print axioms OLH.no_olh_upto_400

-- Remarks.lean
#check @OLH.remark_twelve_m_plus_four
#print axioms OLH.remark_twelve_m_plus_four
#check @OLH.border_iff
#print axioms OLH.border_iff
#check @OLH.border_levels
#print axioms OLH.border_levels
#check @OLH.second_order_16_columns
#print axioms OLH.second_order_16_columns
#check @OLH.second_order_16_le
#print axioms OLH.second_order_16_le
#check @OLH.second_order_16_ge
#print axioms OLH.second_order_16_ge
#check @OLH.second_order_28_columns
#print axioms OLH.second_order_28_columns
#check @OLH.second_order_28_le
#print axioms OLH.second_order_28_le
#check @OLH.second_order_28_ge
#print axioms OLH.second_order_28_ge
#check @OLH.second_order_40_columns
#print axioms OLH.second_order_40_columns
#check @OLH.second_order_40_le
#print axioms OLH.second_order_40_le
#check @OLH.second_order_40_ge
#print axioms OLH.second_order_40_ge
#check @OLH.doubling_matrix_step
#print axioms OLH.doubling_matrix_step
#check @OLH.doubling_matrix
#print axioms OLH.doubling_matrix
#check @OLH.doubling_from_two_runs
#print axioms OLH.doubling_from_two_runs
#check @OLH.multiples_of_16
#print axioms OLH.multiples_of_16
#check @OLH.multiples_of_28
#print axioms OLH.multiples_of_28
#check @OLH.squares
#print axioms OLH.squares
#check @OLH.squares_121
#print axioms OLH.squares_121
#check @OLH.squares_289
#print axioms OLH.squares_289
#check @OLH.squares_361
#print axioms OLH.squares_361
#check @OLH.squares_529
#print axioms OLH.squares_529
#check @OLH.squares_625
#print axioms OLH.squares_625
#check @OLH.squares_729
#print axioms OLH.squares_729
#check @OLH.squares_841
#print axioms OLH.squares_841
#check @OLH.circulant_blocks_1
#print axioms OLH.circulant_blocks_1
#check @OLH.circulant_blocks_1_rows
#print axioms OLH.circulant_blocks_1_rows
#check @OLH.circulant_blocks_2
#print axioms OLH.circulant_blocks_2
#check @OLH.distances_16
#print axioms OLH.distances_16
#check @OLH.distances_16_max
#print axioms OLH.distances_16_max
#check @OLH.distances_16_min
#print axioms OLH.distances_16_min
#check @OLH.distances_28
#print axioms OLH.distances_28
#check @OLH.distances_28_max
#print axioms OLH.distances_28_max
#check @OLH.distances_28_min
#print axioms OLH.distances_28_min
#check @OLH.distances_40
#print axioms OLH.distances_40
#check @OLH.distances_40_max
#print axioms OLH.distances_40_max
#check @OLH.distances_40_min
#print axioms OLH.distances_40_min
#check @OLH.distances_32
#print axioms OLH.distances_32
#check @OLH.distances_32_both
#print axioms OLH.distances_32_both
#check @OLH.distances_40_36
#print axioms OLH.distances_40_36
#check @OLH.distances_40_36_both
#print axioms OLH.distances_40_36_both
#check @OLH.distances_56
#print axioms OLH.distances_56
#check @OLH.distances_56_both
#print axioms OLH.distances_56_both
#check @OLH.distances_64
#print axioms OLH.distances_64
#check @OLH.distances_64_both
#print axioms OLH.distances_64_both
#check @OLH.distances_theorem3_a
#print axioms OLH.distances_theorem3_a
#check @OLH.distances_theorem3_b
#print axioms OLH.distances_theorem3_b
