import FC43_d

/-! Columns 20–29 of the 43-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc43_c20 : (col fc43 20).Perm (levels 43) := by decide +kernel
theorem fc43_g20 : rowOK (gramRow fc43 20 36) 20 36 = true := by decide +kernel
theorem fc43_c21 : (col fc43 21).Perm (levels 43) := by decide +kernel
theorem fc43_g21 : rowOK (gramRow fc43 21 36) 21 36 = true := by decide +kernel
theorem fc43_c22 : (col fc43 22).Perm (levels 43) := by decide +kernel
theorem fc43_g22 : rowOK (gramRow fc43 22 36) 22 36 = true := by decide +kernel
theorem fc43_c23 : (col fc43 23).Perm (levels 43) := by decide +kernel
theorem fc43_g23 : rowOK (gramRow fc43 23 36) 23 36 = true := by decide +kernel
theorem fc43_c24 : (col fc43 24).Perm (levels 43) := by decide +kernel
theorem fc43_g24 : rowOK (gramRow fc43 24 36) 24 36 = true := by decide +kernel
theorem fc43_c25 : (col fc43 25).Perm (levels 43) := by decide +kernel
theorem fc43_g25 : rowOK (gramRow fc43 25 36) 25 36 = true := by decide +kernel
theorem fc43_c26 : (col fc43 26).Perm (levels 43) := by decide +kernel
theorem fc43_g26 : rowOK (gramRow fc43 26 36) 26 36 = true := by decide +kernel
theorem fc43_c27 : (col fc43 27).Perm (levels 43) := by decide +kernel
theorem fc43_g27 : rowOK (gramRow fc43 27 36) 27 36 = true := by decide +kernel
theorem fc43_c28 : (col fc43 28).Perm (levels 43) := by decide +kernel
theorem fc43_g28 : rowOK (gramRow fc43 28 36) 28 36 = true := by decide +kernel
theorem fc43_c29 : (col fc43 29).Perm (levels 43) := by decide +kernel
theorem fc43_g29 : rowOK (gramRow fc43 29 36) 29 36 = true := by decide +kernel

end OLH
