import FC32_d

/-! Columns 20–27 of the 32-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc32_c20 : (col fc32 20).Perm (levels 32) := by decide +kernel
theorem fc32_g20 : rowOK (gramRow fc32 20 28) 20 28 = true := by decide +kernel
theorem fc32_c21 : (col fc32 21).Perm (levels 32) := by decide +kernel
theorem fc32_g21 : rowOK (gramRow fc32 21 28) 21 28 = true := by decide +kernel
theorem fc32_c22 : (col fc32 22).Perm (levels 32) := by decide +kernel
theorem fc32_g22 : rowOK (gramRow fc32 22 28) 22 28 = true := by decide +kernel
theorem fc32_c23 : (col fc32 23).Perm (levels 32) := by decide +kernel
theorem fc32_g23 : rowOK (gramRow fc32 23 28) 23 28 = true := by decide +kernel
theorem fc32_c24 : (col fc32 24).Perm (levels 32) := by decide +kernel
theorem fc32_g24 : rowOK (gramRow fc32 24 28) 24 28 = true := by decide +kernel
theorem fc32_c25 : (col fc32 25).Perm (levels 32) := by decide +kernel
theorem fc32_g25 : rowOK (gramRow fc32 25 28) 25 28 = true := by decide +kernel
theorem fc32_c26 : (col fc32 26).Perm (levels 32) := by decide +kernel
theorem fc32_g26 : rowOK (gramRow fc32 26 28) 26 28 = true := by decide +kernel
theorem fc32_c27 : (col fc32 27).Perm (levels 32) := by decide +kernel
theorem fc32_g27 : rowOK (gramRow fc32 27 28) 27 28 = true := by decide +kernel

end OLH
