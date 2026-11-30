import FC53_d

/-! Columns 20–29 of the 53-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc53_c20 : (col fc53 20).Perm (levels 53) := by decide +kernel
theorem fc53_g20 : rowOK (gramRow fc53 20 44) 20 44 = true := by decide +kernel
theorem fc53_c21 : (col fc53 21).Perm (levels 53) := by decide +kernel
theorem fc53_g21 : rowOK (gramRow fc53 21 44) 21 44 = true := by decide +kernel
theorem fc53_c22 : (col fc53 22).Perm (levels 53) := by decide +kernel
theorem fc53_g22 : rowOK (gramRow fc53 22 44) 22 44 = true := by decide +kernel
theorem fc53_c23 : (col fc53 23).Perm (levels 53) := by decide +kernel
theorem fc53_g23 : rowOK (gramRow fc53 23 44) 23 44 = true := by decide +kernel
theorem fc53_c24 : (col fc53 24).Perm (levels 53) := by decide +kernel
theorem fc53_g24 : rowOK (gramRow fc53 24 44) 24 44 = true := by decide +kernel
theorem fc53_c25 : (col fc53 25).Perm (levels 53) := by decide +kernel
theorem fc53_g25 : rowOK (gramRow fc53 25 44) 25 44 = true := by decide +kernel
theorem fc53_c26 : (col fc53 26).Perm (levels 53) := by decide +kernel
theorem fc53_g26 : rowOK (gramRow fc53 26 44) 26 44 = true := by decide +kernel
theorem fc53_c27 : (col fc53 27).Perm (levels 53) := by decide +kernel
theorem fc53_g27 : rowOK (gramRow fc53 27 44) 27 44 = true := by decide +kernel
theorem fc53_c28 : (col fc53 28).Perm (levels 53) := by decide +kernel
theorem fc53_g28 : rowOK (gramRow fc53 28 44) 28 44 = true := by decide +kernel
theorem fc53_c29 : (col fc53 29).Perm (levels 53) := by decide +kernel
theorem fc53_g29 : rowOK (gramRow fc53 29 44) 29 44 = true := by decide +kernel

end OLH
