import ExactKStar

/-!
Prints the statement and axioms of every exact `KStar` and `HasOLH` theorem in `ExactKStar.lean`.
Only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) may appear.
-/

#check @OLH.kstar_two_mod_four
#print axioms OLH.kstar_two_mod_four
#check @OLH.kstar_pow_two_pow_two
#print axioms OLH.kstar_pow_two_pow_two

#check @OLH.kstar_2
#print axioms OLH.kstar_2
#check @OLH.kstar_3
#print axioms OLH.kstar_3
#check @OLH.kstar_4
#print axioms OLH.kstar_4
#check @OLH.kstar_5
#print axioms OLH.kstar_5
#check @OLH.kstar_7
#print axioms OLH.kstar_7
#check @OLH.kstar_13
#print axioms OLH.kstar_13
#check @OLH.kstar_16
#print axioms OLH.kstar_16
#check @OLH.kstar_28
#print axioms OLH.kstar_28
#check @OLH.kstar_29
#print axioms OLH.kstar_29
#check @OLH.kstar_33
#print axioms OLH.kstar_33
#check @OLH.kstar_40
#print axioms OLH.kstar_40
#check @OLH.kstar_52
#print axioms OLH.kstar_52
#check @OLH.kstar_53
#print axioms OLH.kstar_53
#check @OLH.kstar_256
#print axioms OLH.kstar_256
#check @OLH.theorem2_complete
#print axioms OLH.theorem2_complete

#check @OLH.hasOLH_8_4
#print axioms OLH.hasOLH_8_4
#check @OLH.hasOLH_9_5
#print axioms OLH.hasOLH_9_5
#check @OLH.hasOLH_11_8
#print axioms OLH.hasOLH_11_8
#check @OLH.hasOLH_12_8
#print axioms OLH.hasOLH_12_8
