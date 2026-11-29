import OLH_corollary1

/-!
Prints the statement and the axioms of every theorem behind Theorem 2 and Corollary 2 of the
paper, and of the two statements of Corollary 1 that are proved through Theorem 2.  Every theorem should depend on `propext`, `Classical.choice` and `Quot.sound` only.
-/

open OLHHasse OLHTheorem2

-- The symbol of the ATLAS library and its properties
#check @padicHilbertSymbol
#print axioms padicHilbertSymbol.mul_right
#print axioms padicHilbertSymbol.eq_formula_of_ne_two
#print axioms padicHilbertSymbol.eq_formula_two
#check @hilb_eq_one_iff
#print axioms hilb_eq_one_iff
#check @hilb_isSymbol
#print axioms hilb_isSymbol

-- The Hasse invariant does not depend on the orthogonal basis
#check @IsSymbol.binary
#print axioms IsSymbol.binary
#check @hasse_perm
#print axioms hasse_perm
#check @exchange
#print axioms exchange
#check @complete
#print axioms complete

-- Theorem 2
#check @theorem2_abstract
#print axioms theorem2_abstract
#check @theorem2
#print axioms theorem2
#check @cols_lt_runs
#print axioms cols_lt_runs

-- The local rules of Appendix C
#check @hilb_odd_units
#print axioms hilb_odd_units
#check @hilb_odd_unit_prime
#print axioms hilb_odd_unit_prime
#check @hilb_two_units
#print axioms hilb_two_units
#check @hilb_two_unit_two
#print axioms hilb_two_unit_two
#check @isSquare_two_of_mod_eight
#print axioms isSquare_two_of_mod_eight
#check @isSquare_odd_of_sq_mod
#print axioms isSquare_odd_of_sq_mod

-- Corollary 2
#check @le_one_of_two_mod_four
#print axioms le_one_of_two_mod_four
#check @saturated_only_odd_square
#print axioms saturated_only_odd_square
#check @no_olh_five_mod_eight
#print axioms no_olh_five_mod_eight
#check @no_olh_seven_mod_eight
#print axioms no_olh_seven_mod_eight
#check @no_olh_plus
#print axioms no_olh_plus
#check @no_olh_nineteen
#print axioms no_olh_nineteen
#check @cor2_bound
#print axioms cor2_bound

-- Table 1 and the exact values
#check @no_olh_33_31
#print axioms no_olh_33_31
#check @no_olh_35_33
#print axioms no_olh_35_33
#check @no_olh_51_49
#print axioms no_olh_51_49
#check @table1_odd_bound
#print axioms table1_odd_bound
#check @kstar_5
#print axioms kstar_5
#check @kstar_7
#print axioms kstar_7
#check @kstar_29
#print axioms kstar_29

-- Corollary 1 through Theorem 2 (run sizes divisible by 4)
#check @no_olh_of_prime_odd_power
#print axioms no_olh_of_prime_odd_power
#check @no_olh_zero_or_eight_mod_twelve
#print axioms no_olh_zero_or_eight_mod_twelve
