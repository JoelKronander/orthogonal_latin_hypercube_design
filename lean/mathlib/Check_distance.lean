import OLH_maximin_converse

/-!
Statements and axioms of the converse of Proposition 6 (b) and of its parity corollary.
Run by `run.sh`; the output is `Check_distance.txt`.
-/

#print OLHDist.SameClass
#check @OLHDist.B_J
#print axioms OLHDist.B_J
#check @OLHDist.J_sq
#print axioms OLHDist.J_sq
#check @OLHDist.attains_converse
#print axioms OLHDist.attains_converse
#check @OLHDist.below_bound_of_parity
#print axioms OLHDist.below_bound_of_parity
#check @OLHDist.below_bound_sub_four
#print axioms OLHDist.below_bound_sub_four
#check @OLHDist.below_bound_52_48
#print axioms OLHDist.below_bound_52_48
