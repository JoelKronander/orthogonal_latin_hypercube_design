import FC36_d

/-! Columns 20–27 of the 36-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc36_c20 : (col fc36 20).Perm (levels 36) := by decide +kernel
theorem fc36_g20 : rowOK (gramRow fc36 20 28) 20 28 = true := by decide +kernel
theorem fc36_c21 : (col fc36 21).Perm (levels 36) := by decide +kernel
theorem fc36_g21 : rowOK (gramRow fc36 21 28) 21 28 = true := by decide +kernel
theorem fc36_c22 : (col fc36 22).Perm (levels 36) := by decide +kernel
theorem fc36_g22 : rowOK (gramRow fc36 22 28) 22 28 = true := by decide +kernel
theorem fc36_c23 : (col fc36 23).Perm (levels 36) := by decide +kernel
theorem fc36_g23 : rowOK (gramRow fc36 23 28) 23 28 = true := by decide +kernel
theorem fc36_c24 : (col fc36 24).Perm (levels 36) := by decide +kernel
theorem fc36_g24 : rowOK (gramRow fc36 24 28) 24 28 = true := by decide +kernel
theorem fc36_c25 : (col fc36 25).Perm (levels 36) := by decide +kernel
theorem fc36_g25 : rowOK (gramRow fc36 25 28) 25 28 = true := by decide +kernel
theorem fc36_c26 : (col fc36 26).Perm (levels 36) := by decide +kernel
theorem fc36_g26 : rowOK (gramRow fc36 26 28) 26 28 = true := by decide +kernel
theorem fc36_c27 : (col fc36 27).Perm (levels 36) := by decide +kernel
theorem fc36_g27 : rowOK (gramRow fc36 27 28) 27 28 = true := by decide +kernel

end OLH
