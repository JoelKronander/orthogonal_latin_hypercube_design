import FC43_d

/-! Columns 0–9 of the 43-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc43_c0 : (col fc43 0).Perm (levels 43) := by decide +kernel
theorem fc43_g0 : rowOK (gramRow fc43 0 36) 0 36 = true := by decide +kernel
theorem fc43_c1 : (col fc43 1).Perm (levels 43) := by decide +kernel
theorem fc43_g1 : rowOK (gramRow fc43 1 36) 1 36 = true := by decide +kernel
theorem fc43_c2 : (col fc43 2).Perm (levels 43) := by decide +kernel
theorem fc43_g2 : rowOK (gramRow fc43 2 36) 2 36 = true := by decide +kernel
theorem fc43_c3 : (col fc43 3).Perm (levels 43) := by decide +kernel
theorem fc43_g3 : rowOK (gramRow fc43 3 36) 3 36 = true := by decide +kernel
theorem fc43_c4 : (col fc43 4).Perm (levels 43) := by decide +kernel
theorem fc43_g4 : rowOK (gramRow fc43 4 36) 4 36 = true := by decide +kernel
theorem fc43_c5 : (col fc43 5).Perm (levels 43) := by decide +kernel
theorem fc43_g5 : rowOK (gramRow fc43 5 36) 5 36 = true := by decide +kernel
theorem fc43_c6 : (col fc43 6).Perm (levels 43) := by decide +kernel
theorem fc43_g6 : rowOK (gramRow fc43 6 36) 6 36 = true := by decide +kernel
theorem fc43_c7 : (col fc43 7).Perm (levels 43) := by decide +kernel
theorem fc43_g7 : rowOK (gramRow fc43 7 36) 7 36 = true := by decide +kernel
theorem fc43_c8 : (col fc43 8).Perm (levels 43) := by decide +kernel
theorem fc43_g8 : rowOK (gramRow fc43 8 36) 8 36 = true := by decide +kernel
theorem fc43_c9 : (col fc43 9).Perm (levels 43) := by decide +kernel
theorem fc43_g9 : rowOK (gramRow fc43 9 36) 9 36 = true := by decide +kernel

end OLH
