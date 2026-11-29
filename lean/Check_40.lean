import OLH40
import OLH40_b
import OLH40_c
import OLH40_d
import OLH_dist40
import OLH_alias40b
import R16
/-!
The designs with 40 runs and the 16-run design of Theorem 7 (their names clash with names in OLH_many.lean).
For every theorem: its statement and the axioms it depends on.
Expected axioms: `propext`, `Classical.choice`, `Quot.sound` and no others.
-/
#check @OLH.olh_40_38
#print axioms OLH.olh_40_38
#check @OLH.kstar_40
#print axioms OLH.kstar_40
#check @OLH.olh_40_38_b
#print axioms OLH.olh_40_38_b
#check @OLH.olh_40_38_c
#print axioms OLH.olh_40_38_c
#check @OLH.olh_40_38_d
#print axioms OLH.olh_40_38_d
#check @OLH.dist_40
#print axioms OLH.dist_40
#check @OLH.alias_40_le
#print axioms OLH.alias_40_le
#check @OLH.alias_40_ge
#print axioms OLH.alias_40_ge
#check @OLH.olh_16_14
#print axioms OLH.olh_16_14
