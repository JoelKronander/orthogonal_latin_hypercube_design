import FC51_d

/-! Columns 20–29 of the 51-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc51_c20 : (col fc51 20).Perm (levels 51) := by decide +kernel
theorem fc51_g20 : rowOK (gramRow fc51 20 44) 20 44 = true := by decide +kernel
theorem fc51_c21 : (col fc51 21).Perm (levels 51) := by decide +kernel
theorem fc51_g21 : rowOK (gramRow fc51 21 44) 21 44 = true := by decide +kernel
theorem fc51_c22 : (col fc51 22).Perm (levels 51) := by decide +kernel
theorem fc51_g22 : rowOK (gramRow fc51 22 44) 22 44 = true := by decide +kernel
theorem fc51_c23 : (col fc51 23).Perm (levels 51) := by decide +kernel
theorem fc51_g23 : rowOK (gramRow fc51 23 44) 23 44 = true := by decide +kernel
theorem fc51_c24 : (col fc51 24).Perm (levels 51) := by decide +kernel
theorem fc51_g24 : rowOK (gramRow fc51 24 44) 24 44 = true := by decide +kernel
theorem fc51_c25 : (col fc51 25).Perm (levels 51) := by decide +kernel
theorem fc51_g25 : rowOK (gramRow fc51 25 44) 25 44 = true := by decide +kernel
theorem fc51_c26 : (col fc51 26).Perm (levels 51) := by decide +kernel
theorem fc51_g26 : rowOK (gramRow fc51 26 44) 26 44 = true := by decide +kernel
theorem fc51_c27 : (col fc51 27).Perm (levels 51) := by decide +kernel
theorem fc51_g27 : rowOK (gramRow fc51 27 44) 27 44 = true := by decide +kernel
theorem fc51_c28 : (col fc51 28).Perm (levels 51) := by decide +kernel
theorem fc51_g28 : rowOK (gramRow fc51 28 44) 28 44 = true := by decide +kernel
theorem fc51_c29 : (col fc51 29).Perm (levels 51) := by decide +kernel
theorem fc51_g29 : rowOK (gramRow fc51 29 44) 29 44 = true := by decide +kernel

end OLH
