import R256
import R256_groups
/-!
The design with 256 runs and 254 columns of Theorem 4, checked entry by entry, and its two classes of runs.
For every theorem: its statement and the axioms it depends on.
Expected axioms: `propext`, `Classical.choice`, `Quot.sound` and no others.
-/
#check @OLH.olh_256_254
#print axioms OLH.olh_256_254
#check @OLH.kstar_256
#print axioms OLH.kstar_256
#check @OLH.rule256_groups
#print axioms OLH.rule256_groups
