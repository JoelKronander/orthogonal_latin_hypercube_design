import FC41_d

/-! Columns 20–29 of the 41-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc41_c20 : (col fc41 20).Perm (levels 41) := by decide +kernel
theorem fc41_g20 : rowOK (gramRow fc41 20 36) 20 36 = true := by decide +kernel
theorem fc41_c21 : (col fc41 21).Perm (levels 41) := by decide +kernel
theorem fc41_g21 : rowOK (gramRow fc41 21 36) 21 36 = true := by decide +kernel
theorem fc41_c22 : (col fc41 22).Perm (levels 41) := by decide +kernel
theorem fc41_g22 : rowOK (gramRow fc41 22 36) 22 36 = true := by decide +kernel
theorem fc41_c23 : (col fc41 23).Perm (levels 41) := by decide +kernel
theorem fc41_g23 : rowOK (gramRow fc41 23 36) 23 36 = true := by decide +kernel
theorem fc41_c24 : (col fc41 24).Perm (levels 41) := by decide +kernel
theorem fc41_g24 : rowOK (gramRow fc41 24 36) 24 36 = true := by decide +kernel
theorem fc41_c25 : (col fc41 25).Perm (levels 41) := by decide +kernel
theorem fc41_g25 : rowOK (gramRow fc41 25 36) 25 36 = true := by decide +kernel
theorem fc41_c26 : (col fc41 26).Perm (levels 41) := by decide +kernel
theorem fc41_g26 : rowOK (gramRow fc41 26 36) 26 36 = true := by decide +kernel
theorem fc41_c27 : (col fc41 27).Perm (levels 41) := by decide +kernel
theorem fc41_g27 : rowOK (gramRow fc41 27 36) 27 36 = true := by decide +kernel
theorem fc41_c28 : (col fc41 28).Perm (levels 41) := by decide +kernel
theorem fc41_g28 : rowOK (gramRow fc41 28 36) 28 36 = true := by decide +kernel
theorem fc41_c29 : (col fc41 29).Perm (levels 41) := by decide +kernel
theorem fc41_g29 : rowOK (gramRow fc41 29 36) 29 36 = true := by decide +kernel

end OLH
