import FC49_d

/-! Columns 20–29 of the 49-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc49_c20 : (col fc49 20).Perm (levels 49) := by decide +kernel
theorem fc49_g20 : rowOK (gramRow fc49 20 40) 20 40 = true := by decide +kernel
theorem fc49_c21 : (col fc49 21).Perm (levels 49) := by decide +kernel
theorem fc49_g21 : rowOK (gramRow fc49 21 40) 21 40 = true := by decide +kernel
theorem fc49_c22 : (col fc49 22).Perm (levels 49) := by decide +kernel
theorem fc49_g22 : rowOK (gramRow fc49 22 40) 22 40 = true := by decide +kernel
theorem fc49_c23 : (col fc49 23).Perm (levels 49) := by decide +kernel
theorem fc49_g23 : rowOK (gramRow fc49 23 40) 23 40 = true := by decide +kernel
theorem fc49_c24 : (col fc49 24).Perm (levels 49) := by decide +kernel
theorem fc49_g24 : rowOK (gramRow fc49 24 40) 24 40 = true := by decide +kernel
theorem fc49_c25 : (col fc49 25).Perm (levels 49) := by decide +kernel
theorem fc49_g25 : rowOK (gramRow fc49 25 40) 25 40 = true := by decide +kernel
theorem fc49_c26 : (col fc49 26).Perm (levels 49) := by decide +kernel
theorem fc49_g26 : rowOK (gramRow fc49 26 40) 26 40 = true := by decide +kernel
theorem fc49_c27 : (col fc49 27).Perm (levels 49) := by decide +kernel
theorem fc49_g27 : rowOK (gramRow fc49 27 40) 27 40 = true := by decide +kernel
theorem fc49_c28 : (col fc49 28).Perm (levels 49) := by decide +kernel
theorem fc49_g28 : rowOK (gramRow fc49 28 40) 28 40 = true := by decide +kernel
theorem fc49_c29 : (col fc49 29).Perm (levels 49) := by decide +kernel
theorem fc49_g29 : rowOK (gramRow fc49 29 40) 29 40 = true := by decide +kernel

end OLH
