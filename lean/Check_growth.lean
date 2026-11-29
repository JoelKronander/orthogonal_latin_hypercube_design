import OLH_oa
import OLH_cube
import OLH_growth
/-!
Lemma 2, cubes of primes and the growth theorems (Section 4.6).
For every theorem: its statement and the axioms it depends on.
Expected axioms: `propext`, `Classical.choice`, `Quot.sound` and no others.
-/
#check @OLH.oa_isOLH
#print axioms OLH.oa_isOLH
#check @OLH.exists_cube
#print axioms OLH.exists_cube
#check @OLH.growth_odd
#print axioms OLH.growth_odd
#check @OLH.growth_four_of_arrays
#print axioms OLH.growth_four_of_arrays
#check @OLH.growth_all
#print axioms OLH.growth_all
