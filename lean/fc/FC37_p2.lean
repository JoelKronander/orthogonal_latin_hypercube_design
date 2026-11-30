import FC37_d

/-! Columns 20–27 of the 37-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc37_c20 : (col fc37 20).Perm (levels 37) := by decide +kernel
theorem fc37_g20 : rowOK (gramRow fc37 20 28) 20 28 = true := by decide +kernel
theorem fc37_c21 : (col fc37 21).Perm (levels 37) := by decide +kernel
theorem fc37_g21 : rowOK (gramRow fc37 21 28) 21 28 = true := by decide +kernel
theorem fc37_c22 : (col fc37 22).Perm (levels 37) := by decide +kernel
theorem fc37_g22 : rowOK (gramRow fc37 22 28) 22 28 = true := by decide +kernel
theorem fc37_c23 : (col fc37 23).Perm (levels 37) := by decide +kernel
theorem fc37_g23 : rowOK (gramRow fc37 23 28) 23 28 = true := by decide +kernel
theorem fc37_c24 : (col fc37 24).Perm (levels 37) := by decide +kernel
theorem fc37_g24 : rowOK (gramRow fc37 24 28) 24 28 = true := by decide +kernel
theorem fc37_c25 : (col fc37 25).Perm (levels 37) := by decide +kernel
theorem fc37_g25 : rowOK (gramRow fc37 25 28) 25 28 = true := by decide +kernel
theorem fc37_c26 : (col fc37 26).Perm (levels 37) := by decide +kernel
theorem fc37_g26 : rowOK (gramRow fc37 26 28) 26 28 = true := by decide +kernel
theorem fc37_c27 : (col fc37 27).Perm (levels 37) := by decide +kernel
theorem fc37_g27 : rowOK (gramRow fc37 27 28) 27 28 = true := by decide +kernel

end OLH
