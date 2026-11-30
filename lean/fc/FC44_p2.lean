import FC44_d

/-! Columns 20–29 of the 44-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc44_c20 : (col fc44 20).Perm (levels 44) := by decide +kernel
theorem fc44_g20 : rowOK (gramRow fc44 20 36) 20 36 = true := by decide +kernel
theorem fc44_c21 : (col fc44 21).Perm (levels 44) := by decide +kernel
theorem fc44_g21 : rowOK (gramRow fc44 21 36) 21 36 = true := by decide +kernel
theorem fc44_c22 : (col fc44 22).Perm (levels 44) := by decide +kernel
theorem fc44_g22 : rowOK (gramRow fc44 22 36) 22 36 = true := by decide +kernel
theorem fc44_c23 : (col fc44 23).Perm (levels 44) := by decide +kernel
theorem fc44_g23 : rowOK (gramRow fc44 23 36) 23 36 = true := by decide +kernel
theorem fc44_c24 : (col fc44 24).Perm (levels 44) := by decide +kernel
theorem fc44_g24 : rowOK (gramRow fc44 24 36) 24 36 = true := by decide +kernel
theorem fc44_c25 : (col fc44 25).Perm (levels 44) := by decide +kernel
theorem fc44_g25 : rowOK (gramRow fc44 25 36) 25 36 = true := by decide +kernel
theorem fc44_c26 : (col fc44 26).Perm (levels 44) := by decide +kernel
theorem fc44_g26 : rowOK (gramRow fc44 26 36) 26 36 = true := by decide +kernel
theorem fc44_c27 : (col fc44 27).Perm (levels 44) := by decide +kernel
theorem fc44_g27 : rowOK (gramRow fc44 27 36) 27 36 = true := by decide +kernel
theorem fc44_c28 : (col fc44 28).Perm (levels 44) := by decide +kernel
theorem fc44_g28 : rowOK (gramRow fc44 28 36) 28 36 = true := by decide +kernel
theorem fc44_c29 : (col fc44 29).Perm (levels 44) := by decide +kernel
theorem fc44_g29 : rowOK (gramRow fc44 29 36) 29 36 = true := by decide +kernel

end OLH
