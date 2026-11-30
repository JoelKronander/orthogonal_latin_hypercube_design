import FC61_d

/-! Columns 20–29 of the 61-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc61_c20 : (col fc61 20).Perm (levels 61) := by decide +kernel
theorem fc61_g20 : rowOK (gramRow fc61 20 52) 20 52 = true := by decide +kernel
theorem fc61_c21 : (col fc61 21).Perm (levels 61) := by decide +kernel
theorem fc61_g21 : rowOK (gramRow fc61 21 52) 21 52 = true := by decide +kernel
theorem fc61_c22 : (col fc61 22).Perm (levels 61) := by decide +kernel
theorem fc61_g22 : rowOK (gramRow fc61 22 52) 22 52 = true := by decide +kernel
theorem fc61_c23 : (col fc61 23).Perm (levels 61) := by decide +kernel
theorem fc61_g23 : rowOK (gramRow fc61 23 52) 23 52 = true := by decide +kernel
theorem fc61_c24 : (col fc61 24).Perm (levels 61) := by decide +kernel
theorem fc61_g24 : rowOK (gramRow fc61 24 52) 24 52 = true := by decide +kernel
theorem fc61_c25 : (col fc61 25).Perm (levels 61) := by decide +kernel
theorem fc61_g25 : rowOK (gramRow fc61 25 52) 25 52 = true := by decide +kernel
theorem fc61_c26 : (col fc61 26).Perm (levels 61) := by decide +kernel
theorem fc61_g26 : rowOK (gramRow fc61 26 52) 26 52 = true := by decide +kernel
theorem fc61_c27 : (col fc61 27).Perm (levels 61) := by decide +kernel
theorem fc61_g27 : rowOK (gramRow fc61 27 52) 27 52 = true := by decide +kernel
theorem fc61_c28 : (col fc61 28).Perm (levels 61) := by decide +kernel
theorem fc61_g28 : rowOK (gramRow fc61 28 52) 28 52 = true := by decide +kernel
theorem fc61_c29 : (col fc61 29).Perm (levels 61) := by decide +kernel
theorem fc61_g29 : rowOK (gramRow fc61 29 52) 29 52 = true := by decide +kernel

end OLH
