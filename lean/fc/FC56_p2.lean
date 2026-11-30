import FC56_d

/-! Columns 20–29 of the 56-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc56_c20 : (col fc56 20).Perm (levels 56) := by decide +kernel
theorem fc56_g20 : rowOK (gramRow fc56 20 52) 20 52 = true := by decide +kernel
theorem fc56_c21 : (col fc56 21).Perm (levels 56) := by decide +kernel
theorem fc56_g21 : rowOK (gramRow fc56 21 52) 21 52 = true := by decide +kernel
theorem fc56_c22 : (col fc56 22).Perm (levels 56) := by decide +kernel
theorem fc56_g22 : rowOK (gramRow fc56 22 52) 22 52 = true := by decide +kernel
theorem fc56_c23 : (col fc56 23).Perm (levels 56) := by decide +kernel
theorem fc56_g23 : rowOK (gramRow fc56 23 52) 23 52 = true := by decide +kernel
theorem fc56_c24 : (col fc56 24).Perm (levels 56) := by decide +kernel
theorem fc56_g24 : rowOK (gramRow fc56 24 52) 24 52 = true := by decide +kernel
theorem fc56_c25 : (col fc56 25).Perm (levels 56) := by decide +kernel
theorem fc56_g25 : rowOK (gramRow fc56 25 52) 25 52 = true := by decide +kernel
theorem fc56_c26 : (col fc56 26).Perm (levels 56) := by decide +kernel
theorem fc56_g26 : rowOK (gramRow fc56 26 52) 26 52 = true := by decide +kernel
theorem fc56_c27 : (col fc56 27).Perm (levels 56) := by decide +kernel
theorem fc56_g27 : rowOK (gramRow fc56 27 52) 27 52 = true := by decide +kernel
theorem fc56_c28 : (col fc56 28).Perm (levels 56) := by decide +kernel
theorem fc56_g28 : rowOK (gramRow fc56 28 52) 28 52 = true := by decide +kernel
theorem fc56_c29 : (col fc56 29).Perm (levels 56) := by decide +kernel
theorem fc56_g29 : rowOK (gramRow fc56 29 52) 29 52 = true := by decide +kernel

end OLH
