import TighterBounds

/-!
Prints the statement and axioms of every general theorem and concrete upper bound in
`TighterBounds.lean`.  Only the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) may appear.
-/

#check @OLHCancel.rep_two_cols
#print axioms OLHCancel.rep_two_cols
#check @OLH.colsLe_one_mod_four_three
#print axioms OLH.colsLe_one_mod_four_three
#check @OLH.colsLe_one_mod_four_prime
#print axioms OLH.colsLe_one_mod_four_prime
#check @OLH.colsLe_three_mod_four_three
#print axioms OLH.colsLe_three_mod_four_three
#check @OLH.colsLe_three_mod_four_prime
#print axioms OLH.colsLe_three_mod_four_prime
#check @OLH.colsLe_three_mod_four_sub_prime
#print axioms OLH.colsLe_three_mod_four_sub_prime
#check @OLH.colsLe_one_mod_four_three_even
#print axioms OLH.colsLe_one_mod_four_three_even
#check @OLH.colsLe_three_adic_integral
#print axioms OLH.colsLe_three_adic_integral

#check @OLH.bound_9
#print axioms OLH.bound_9
#check @OLH.bound_33
#print axioms OLH.bound_33
#check @OLH.bound_35
#print axioms OLH.bound_35
#check @OLH.bound_51
#print axioms OLH.bound_51
#check @OLH.bound_81
#print axioms OLH.bound_81
#check @OLH.bound_99
#print axioms OLH.bound_99
#check @OLH.bound_105
#print axioms OLH.bound_105
#check @OLH.bound_123
#print axioms OLH.bound_123
#check @OLH.bound_145
#print axioms OLH.bound_145
#check @OLH.bound_153
#print axioms OLH.bound_153
#check @OLH.bound_155
#print axioms OLH.bound_155
#check @OLH.bound_171
#print axioms OLH.bound_171
#check @OLH.bound_177
#print axioms OLH.bound_177
#check @OLH.bound_195
#print axioms OLH.bound_195
#check @OLH.bound_369
#print axioms OLH.bound_369
#check @OLH.bound_419
#print axioms OLH.bound_419
#check @OLH.bound_507
#print axioms OLH.bound_507
#check @OLH.bound_659
#print axioms OLH.bound_659
