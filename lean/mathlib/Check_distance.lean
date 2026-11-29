import OLH_maximin_converse
import OLH_rule_distance

/-!
Statements and axioms of the converse of Proposition 6 (b) and of its parity corollary, and of
the distances between the runs of the designs of Theorem 4.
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
#print OLHDist.halfOf
#check @OLHDist.design_two_distances
#print axioms OLHDist.design_two_distances
#check @OLHDist.rule_two_distances
#print axioms OLHDist.rule_two_distances
#check @OLHDist.rule_attains_all
#print axioms OLHDist.rule_attains_all
