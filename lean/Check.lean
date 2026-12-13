import Theorem1
import Theorem2
import Theorem3
import Theorem4
import Theorem5
import Remarks
import OddBounds
import FurtherDistances

/-!
Prints the statement of every theorem of the top-level files (and of `Theorem4/Shadow.lean` and
`Remarks/UpTo400.lean`) and the axioms it depends on:  `lake env lean Check.lean > check_output.txt`.
The statements of `Theorem1.lean` to `Theorem5.lean` and of `Remarks.lean` come first, in the order of
the paper; the statements of `OddBounds.lean` and `FurtherDistances.lean`, which the paper mentions
without printing them, come last.  The files have no designs: for Theorem 2 Lean has the upper bounds,
and the designs are checked by a program.  The only axioms that may appear are the three standard ones
of Lean: `propext`, `Classical.choice` and `Quot.sound`.
-/

-- Theorem1.lean
#check @OLH.cols_le_pred
#print axioms OLH.cols_le_pred
#check @OLH.completion_lemma
#print axioms OLH.completion_lemma
#check @OLH.theorem1
#print axioms OLH.theorem1
#check @OLH.sum_of_two_squares_equivalent
#print axioms OLH.sum_of_two_squares_equivalent
#check @OLH.theorem1_mod_twelve
#print axioms OLH.theorem1_mod_twelve

-- Theorem2.lean
#check @OLH.proposition1
#print axioms OLH.proposition1
#check @OLH.theorem2_upper
#print axioms OLH.theorem2_upper

-- Theorem3.lean
#check @OLH.proposition2_levels
#print axioms OLH.proposition2_levels
#check @OLH.proposition2_inner_product
#print axioms OLH.proposition2_inner_product
#check @OLH.theorem3_a
#print axioms OLH.theorem3_a
#check @OLH.theorem3_b
#print axioms OLH.theorem3_b

-- Theorem4.lean
#check @OLH.theorem4_bound
#print axioms OLH.theorem4_bound
#check @OLH.theorem4_classes
#print axioms OLH.theorem4_classes
#check @OLH.theorem4_equality
#print axioms OLH.theorem4_equality

-- Theorem5.lean
#check @OLH.theorem5
#print axioms OLH.theorem5
#check @OLH.theorem5_attains
#print axioms OLH.theorem5_attains
#check @OLH.theorem5_columns
#print axioms OLH.theorem5_columns
#check @OLH.theorem5_run_sizes
#print axioms OLH.theorem5_run_sizes
#check @OLH.theorem5_52
#print axioms OLH.theorem5_52
#check @OLH.proposition3
#print axioms OLH.proposition3
#check @OLH.proposition3_two_cases
#print axioms OLH.proposition3_two_cases
#check @OLH.proposition3_28
#print axioms OLH.proposition3_28

-- Remarks.lean, with Theorem4/Shadow.lean and Remarks/UpTo400.lean
#check @OLH.shadow_of_simplex
#print axioms OLH.shadow_of_simplex
#check @OLH.rational_completion_lemma
#print axioms OLH.rational_completion_lemma
#check @OLH.rational_matrices_iff
#print axioms OLH.rational_matrices_iff
#check @OLH.remark_twelve_m_plus_four
#print axioms OLH.remark_twelve_m_plus_four
#check @OLH.table_upper_bounds
#print axioms OLH.table_upper_bounds
#check @OLH.allowed400_eq
#print axioms OLH.allowed400_eq
#check @OLH.allowed400_length
#print axioms OLH.allowed400_length
#check @OLH.allowed400_sum_of_two_squares
#print axioms OLH.allowed400_sum_of_two_squares
#check @OLH.no_olh_upto_400
#print axioms OLH.no_olh_upto_400
#check @OLH.border_iff
#print axioms OLH.border_iff
#check @OLH.border_levels
#print axioms OLH.border_levels
#check @OLH.grid_designs_equations
#print axioms OLH.grid_designs_equations
#check @OLH.grid_designs_congruence
#print axioms OLH.grid_designs_congruence
#check @OLH.grid_designs_columns
#print axioms OLH.grid_designs_columns
#check @OLH.grid_designs_distance
#print axioms OLH.grid_designs_distance
#check @OLH.levels_modulo
#print axioms OLH.levels_modulo
#check @OLH.powers_of_two_upper
#print axioms OLH.powers_of_two_upper
#check @OLH.circulant_blocks_border
#print axioms OLH.circulant_blocks_border
#check @OLH.distances_theorem3_a
#print axioms OLH.distances_theorem3_a

-- OddBounds.lean (proved in Lean, not printed in the paper)
#check @OLH.five_mod_eight_bound
#print axioms OLH.five_mod_eight_bound
#check @OLH.thirteen_runs_bound
#print axioms OLH.thirteen_runs_bound
#check @OLH.thirty_three_runs_bound
#print axioms OLH.thirty_three_runs_bound
#check @OLH.four_odd_run_sizes
#print axioms OLH.four_odd_run_sizes
#check @OLH.completion_lemma_pair
#print axioms OLH.completion_lemma_pair
#check @OLH.odd_table
#print axioms OLH.odd_table
#check @OLH.odd_classes
#print axioms OLH.odd_classes
#check @OLH.prime_divisor_bound
#print axioms OLH.prime_divisor_bound
#check @OLH.prime_divisor_125
#print axioms OLH.prime_divisor_125

-- FurtherDistances.lean (proved in Lean, not printed in the paper)
#check @OLH.distance_corollary
#print axioms OLH.distance_corollary
#check @OLH.distance_corollary_sub_four
#print axioms OLH.distance_corollary_sub_four
#check @OLH.second_order_cubes
#print axioms OLH.second_order_cubes
#check @OLH.second_order_bound
#print axioms OLH.second_order_bound
#check @OLH.second_order_equality
#print axioms OLH.second_order_equality
