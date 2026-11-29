import FC33_d

/-! Columns 20–27 of the 33-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc33_c20 : (col fc33 20).Perm (levels 33) := by decide +kernel
theorem fc33_g20 : rowOK (gramRow fc33 20 28) 20 28 = true := by decide +kernel
theorem fc33_c21 : (col fc33 21).Perm (levels 33) := by decide +kernel
theorem fc33_g21 : rowOK (gramRow fc33 21 28) 21 28 = true := by decide +kernel
theorem fc33_c22 : (col fc33 22).Perm (levels 33) := by decide +kernel
theorem fc33_g22 : rowOK (gramRow fc33 22 28) 22 28 = true := by decide +kernel
theorem fc33_c23 : (col fc33 23).Perm (levels 33) := by decide +kernel
theorem fc33_g23 : rowOK (gramRow fc33 23 28) 23 28 = true := by decide +kernel
theorem fc33_c24 : (col fc33 24).Perm (levels 33) := by decide +kernel
theorem fc33_g24 : rowOK (gramRow fc33 24 28) 24 28 = true := by decide +kernel
theorem fc33_c25 : (col fc33 25).Perm (levels 33) := by decide +kernel
theorem fc33_g25 : rowOK (gramRow fc33 25 28) 25 28 = true := by decide +kernel
theorem fc33_c26 : (col fc33 26).Perm (levels 33) := by decide +kernel
theorem fc33_g26 : rowOK (gramRow fc33 26 28) 26 28 = true := by decide +kernel
theorem fc33_c27 : (col fc33 27).Perm (levels 33) := by decide +kernel
theorem fc33_g27 : rowOK (gramRow fc33 27 28) 27 28 = true := by decide +kernel

end OLH
