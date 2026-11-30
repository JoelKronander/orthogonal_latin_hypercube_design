import FC40_d

/-! Columns 20–29 of the 40-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc40_c20 : (col fc40 20).Perm (levels 40) := by decide +kernel
theorem fc40_g20 : rowOK (gramRow fc40 20 36) 20 36 = true := by decide +kernel
theorem fc40_c21 : (col fc40 21).Perm (levels 40) := by decide +kernel
theorem fc40_g21 : rowOK (gramRow fc40 21 36) 21 36 = true := by decide +kernel
theorem fc40_c22 : (col fc40 22).Perm (levels 40) := by decide +kernel
theorem fc40_g22 : rowOK (gramRow fc40 22 36) 22 36 = true := by decide +kernel
theorem fc40_c23 : (col fc40 23).Perm (levels 40) := by decide +kernel
theorem fc40_g23 : rowOK (gramRow fc40 23 36) 23 36 = true := by decide +kernel
theorem fc40_c24 : (col fc40 24).Perm (levels 40) := by decide +kernel
theorem fc40_g24 : rowOK (gramRow fc40 24 36) 24 36 = true := by decide +kernel
theorem fc40_c25 : (col fc40 25).Perm (levels 40) := by decide +kernel
theorem fc40_g25 : rowOK (gramRow fc40 25 36) 25 36 = true := by decide +kernel
theorem fc40_c26 : (col fc40 26).Perm (levels 40) := by decide +kernel
theorem fc40_g26 : rowOK (gramRow fc40 26 36) 26 36 = true := by decide +kernel
theorem fc40_c27 : (col fc40 27).Perm (levels 40) := by decide +kernel
theorem fc40_g27 : rowOK (gramRow fc40 27 36) 27 36 = true := by decide +kernel
theorem fc40_c28 : (col fc40 28).Perm (levels 40) := by decide +kernel
theorem fc40_g28 : rowOK (gramRow fc40 28 36) 28 36 = true := by decide +kernel
theorem fc40_c29 : (col fc40 29).Perm (levels 40) := by decide +kernel
theorem fc40_g29 : rowOK (gramRow fc40 29 36) 29 36 = true := by decide +kernel

end OLH
