import OLH_rate
import OLH_corollary4
import OLH_multiples

/-!
Statements and axioms of the lift, of ψ(v²) ≥ v, of the columns of signs, of Theorem 7 with a
rate and of Corollary 4.  None of them has a hypothesis.
Run by `run.sh`; the output is `Check_rate.txt`.
-/

#check @OLH.tprod_isOLH
#print axioms OLH.tprod_isOLH
#check @OLH.h4lift_isOLH
#print axioms OLH.h4lift_isOLH
#check @OLH.exists_h4lift
#print axioms OLH.exists_h4lift
#print OLH.IsH4Coeff
#print OLHTour.IsDRT
#check @OLHTour.layer_dot
#print axioms OLHTour.layer_dot
#check @OLHTour.psi_sq
#print axioms OLHTour.psi_sq
#check @OLHTour.exists_olh_four_sq
#print axioms OLHTour.exists_olh_four_sq
#check @OLHTour.jacobsthal
#print axioms OLHTour.jacobsthal
#check @OLHTour.paley_isDRT
#print axioms OLHTour.paley_isDRT
#check @OLHTour.oaF_isOA
#print axioms OLHTour.oaF_isOA
#check @OLHTour.exists_olh_sq
#print axioms OLHTour.exists_olh_sq
#check @OLHTour.exists_olh_four_primePow
#print axioms OLHTour.exists_olh_four_primePow
#check @OLHTour.exists_olh_four_nine
#print axioms OLHTour.exists_olh_four_nine
#check @OLHTour.orthSigns_stack
#print axioms OLHTour.orthSigns_stack
#check @OLHTour.pal_signs
#print axioms OLHTour.pal_signs
#check @OLHTour.syl_signs
#print axioms OLHTour.syl_signs
#check @OLHTour.exists_split
#print axioms OLHTour.exists_split
#check @OLHTour.exists_paley
#print axioms OLHTour.exists_paley
#check @OLHTour.exists_signs
#print axioms OLHTour.exists_signs
#check @OLHTour.growth_four_cubic
#print axioms OLHTour.growth_four_cubic
#check @OLHTour.growth_four_rate
#print axioms OLHTour.growth_four_rate
#check @OLHTour.growth_all_unconditional
#print axioms OLHTour.growth_all_unconditional
#check @OLHTour.exists_olh_mul_16
#print axioms OLHTour.exists_olh_mul_16
#check @OLHTour.exists_olh_mul_28
#print axioms OLHTour.exists_olh_mul_28
