import FC35_d

/-! Columns 20–27 of the 35-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc35_c20 : (col fc35 20).Perm (levels 35) := by decide +kernel
theorem fc35_g20 : rowOK (gramRow fc35 20 28) 20 28 = true := by decide +kernel
theorem fc35_c21 : (col fc35 21).Perm (levels 35) := by decide +kernel
theorem fc35_g21 : rowOK (gramRow fc35 21 28) 21 28 = true := by decide +kernel
theorem fc35_c22 : (col fc35 22).Perm (levels 35) := by decide +kernel
theorem fc35_g22 : rowOK (gramRow fc35 22 28) 22 28 = true := by decide +kernel
theorem fc35_c23 : (col fc35 23).Perm (levels 35) := by decide +kernel
theorem fc35_g23 : rowOK (gramRow fc35 23 28) 23 28 = true := by decide +kernel
theorem fc35_c24 : (col fc35 24).Perm (levels 35) := by decide +kernel
theorem fc35_g24 : rowOK (gramRow fc35 24 28) 24 28 = true := by decide +kernel
theorem fc35_c25 : (col fc35 25).Perm (levels 35) := by decide +kernel
theorem fc35_g25 : rowOK (gramRow fc35 25 28) 25 28 = true := by decide +kernel
theorem fc35_c26 : (col fc35 26).Perm (levels 35) := by decide +kernel
theorem fc35_g26 : rowOK (gramRow fc35 26 28) 26 28 = true := by decide +kernel
theorem fc35_c27 : (col fc35 27).Perm (levels 35) := by decide +kernel
theorem fc35_g27 : rowOK (gramRow fc35 27 28) 27 28 = true := by decide +kernel

end OLH
