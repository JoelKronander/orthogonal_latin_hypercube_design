import FC39_d

/-! Columns 20–29 of the 39-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc39_c20 : (col fc39 20).Perm (levels 39) := by decide +kernel
theorem fc39_g20 : rowOK (gramRow fc39 20 32) 20 32 = true := by decide +kernel
theorem fc39_c21 : (col fc39 21).Perm (levels 39) := by decide +kernel
theorem fc39_g21 : rowOK (gramRow fc39 21 32) 21 32 = true := by decide +kernel
theorem fc39_c22 : (col fc39 22).Perm (levels 39) := by decide +kernel
theorem fc39_g22 : rowOK (gramRow fc39 22 32) 22 32 = true := by decide +kernel
theorem fc39_c23 : (col fc39 23).Perm (levels 39) := by decide +kernel
theorem fc39_g23 : rowOK (gramRow fc39 23 32) 23 32 = true := by decide +kernel
theorem fc39_c24 : (col fc39 24).Perm (levels 39) := by decide +kernel
theorem fc39_g24 : rowOK (gramRow fc39 24 32) 24 32 = true := by decide +kernel
theorem fc39_c25 : (col fc39 25).Perm (levels 39) := by decide +kernel
theorem fc39_g25 : rowOK (gramRow fc39 25 32) 25 32 = true := by decide +kernel
theorem fc39_c26 : (col fc39 26).Perm (levels 39) := by decide +kernel
theorem fc39_g26 : rowOK (gramRow fc39 26 32) 26 32 = true := by decide +kernel
theorem fc39_c27 : (col fc39 27).Perm (levels 39) := by decide +kernel
theorem fc39_g27 : rowOK (gramRow fc39 27 32) 27 32 = true := by decide +kernel
theorem fc39_c28 : (col fc39 28).Perm (levels 39) := by decide +kernel
theorem fc39_g28 : rowOK (gramRow fc39 28 32) 28 32 = true := by decide +kernel
theorem fc39_c29 : (col fc39 29).Perm (levels 39) := by decide +kernel
theorem fc39_g29 : rowOK (gramRow fc39 29 32) 29 32 = true := by decide +kernel

end OLH
