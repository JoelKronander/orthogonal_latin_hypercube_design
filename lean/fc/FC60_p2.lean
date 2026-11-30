import FC60_d

/-! Columns 20–29 of the 60-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc60_c20 : (col fc60 20).Perm (levels 60) := by decide +kernel
theorem fc60_g20 : rowOK (gramRow fc60 20 52) 20 52 = true := by decide +kernel
theorem fc60_c21 : (col fc60 21).Perm (levels 60) := by decide +kernel
theorem fc60_g21 : rowOK (gramRow fc60 21 52) 21 52 = true := by decide +kernel
theorem fc60_c22 : (col fc60 22).Perm (levels 60) := by decide +kernel
theorem fc60_g22 : rowOK (gramRow fc60 22 52) 22 52 = true := by decide +kernel
theorem fc60_c23 : (col fc60 23).Perm (levels 60) := by decide +kernel
theorem fc60_g23 : rowOK (gramRow fc60 23 52) 23 52 = true := by decide +kernel
theorem fc60_c24 : (col fc60 24).Perm (levels 60) := by decide +kernel
theorem fc60_g24 : rowOK (gramRow fc60 24 52) 24 52 = true := by decide +kernel
theorem fc60_c25 : (col fc60 25).Perm (levels 60) := by decide +kernel
theorem fc60_g25 : rowOK (gramRow fc60 25 52) 25 52 = true := by decide +kernel
theorem fc60_c26 : (col fc60 26).Perm (levels 60) := by decide +kernel
theorem fc60_g26 : rowOK (gramRow fc60 26 52) 26 52 = true := by decide +kernel
theorem fc60_c27 : (col fc60 27).Perm (levels 60) := by decide +kernel
theorem fc60_g27 : rowOK (gramRow fc60 27 52) 27 52 = true := by decide +kernel
theorem fc60_c28 : (col fc60 28).Perm (levels 60) := by decide +kernel
theorem fc60_g28 : rowOK (gramRow fc60 28 52) 28 52 = true := by decide +kernel
theorem fc60_c29 : (col fc60 29).Perm (levels 60) := by decide +kernel
theorem fc60_g29 : rowOK (gramRow fc60 29 52) 29 52 = true := by decide +kernel

end OLH
