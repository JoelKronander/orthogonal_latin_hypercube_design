import OLH_rate

/-!
Statements and axioms of the lift, of ψ(v²) ≥ v and of Theorem 7 with a rate.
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
#print OLHTour.TurynSigns
#check @OLHTour.growth_four_cubic
#print axioms OLHTour.growth_four_cubic
#check @OLHTour.growth_four_rate
#print axioms OLHTour.growth_four_rate
