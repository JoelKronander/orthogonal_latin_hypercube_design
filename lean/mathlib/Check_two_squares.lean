import OLH_two_squares
import OLH_theorem1a

/-!
Statements and axioms of the theorems that use the classical theorem on sums of two squares,
and of Theorem 1 (a) through Proposition 5 (`OLH_theorem1a.lean`).
Run by `run.sh`; the output is `Check_two_squares.txt`.
-/

#check @OLH.sq_add_sq_iff_even
#print axioms OLH.sq_add_sq_iff_even
#check @OLH.law_iff_sq_add_sq
#print axioms OLH.law_iff_sq_add_sq
#check @OLH.law_iff_even
#print axioms OLH.law_iff_even
#check @OLH.sq_add_sq_of_four_dvd
#print axioms OLH.sq_add_sq_of_four_dvd
#check @OLH.no_olh_of_not_sq_add_sq
#print axioms OLH.no_olh_of_not_sq_add_sq
#check @OLH.law_iff_twelve
#print axioms OLH.law_iff_twelve
#check @OLH.border_of_law
#print axioms OLH.border_of_law
#check @OLH.border_iff_law
#print axioms OLH.border_iff_law
#check @OLHTheorem2.even_multiplicity_of_olh
#print axioms OLHTheorem2.even_multiplicity_of_olh
#check @OLHTheorem2.sq_add_sq_of_four_dvd_hasse
#print axioms OLHTheorem2.sq_add_sq_of_four_dvd_hasse
#check @OLHTheorem2.law_of_four_dvd_hasse
#print axioms OLHTheorem2.law_of_four_dvd_hasse
