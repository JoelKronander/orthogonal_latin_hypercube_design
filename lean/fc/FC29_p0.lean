import FC29_d

/-! Columns 0–9 of the 29-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc29_c0 : (col fc29 0).Perm (levels 29) := by decide +kernel
theorem fc29_g0 : rowOK (gramRow fc29 0 24) 0 24 = true := by decide +kernel
theorem fc29_c1 : (col fc29 1).Perm (levels 29) := by decide +kernel
theorem fc29_g1 : rowOK (gramRow fc29 1 24) 1 24 = true := by decide +kernel
theorem fc29_c2 : (col fc29 2).Perm (levels 29) := by decide +kernel
theorem fc29_g2 : rowOK (gramRow fc29 2 24) 2 24 = true := by decide +kernel
theorem fc29_c3 : (col fc29 3).Perm (levels 29) := by decide +kernel
theorem fc29_g3 : rowOK (gramRow fc29 3 24) 3 24 = true := by decide +kernel
theorem fc29_c4 : (col fc29 4).Perm (levels 29) := by decide +kernel
theorem fc29_g4 : rowOK (gramRow fc29 4 24) 4 24 = true := by decide +kernel
theorem fc29_c5 : (col fc29 5).Perm (levels 29) := by decide +kernel
theorem fc29_g5 : rowOK (gramRow fc29 5 24) 5 24 = true := by decide +kernel
theorem fc29_c6 : (col fc29 6).Perm (levels 29) := by decide +kernel
theorem fc29_g6 : rowOK (gramRow fc29 6 24) 6 24 = true := by decide +kernel
theorem fc29_c7 : (col fc29 7).Perm (levels 29) := by decide +kernel
theorem fc29_g7 : rowOK (gramRow fc29 7 24) 7 24 = true := by decide +kernel
theorem fc29_c8 : (col fc29 8).Perm (levels 29) := by decide +kernel
theorem fc29_g8 : rowOK (gramRow fc29 8 24) 8 24 = true := by decide +kernel
theorem fc29_c9 : (col fc29 9).Perm (levels 29) := by decide +kernel
theorem fc29_g9 : rowOK (gramRow fc29 9 24) 9 24 = true := by decide +kernel

end OLH
