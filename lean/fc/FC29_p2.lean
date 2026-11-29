import FC29_d

/-! Columns 20–23 of the 29-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc29_c20 : (col fc29 20).Perm (levels 29) := by decide +kernel
theorem fc29_g20 : rowOK (gramRow fc29 20 24) 20 24 = true := by decide +kernel
theorem fc29_c21 : (col fc29 21).Perm (levels 29) := by decide +kernel
theorem fc29_g21 : rowOK (gramRow fc29 21 24) 21 24 = true := by decide +kernel
theorem fc29_c22 : (col fc29 22).Perm (levels 29) := by decide +kernel
theorem fc29_g22 : rowOK (gramRow fc29 22 24) 22 24 = true := by decide +kernel
theorem fc29_c23 : (col fc29 23).Perm (levels 29) := by decide +kernel
theorem fc29_g23 : rowOK (gramRow fc29 23 24) 23 24 = true := by decide +kernel

end OLH
