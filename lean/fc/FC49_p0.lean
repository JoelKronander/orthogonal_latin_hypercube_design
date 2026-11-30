import FC49_d

/-! Columns 0–9 of the 49-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc49_c0 : (col fc49 0).Perm (levels 49) := by decide +kernel
theorem fc49_g0 : rowOK (gramRow fc49 0 40) 0 40 = true := by decide +kernel
theorem fc49_c1 : (col fc49 1).Perm (levels 49) := by decide +kernel
theorem fc49_g1 : rowOK (gramRow fc49 1 40) 1 40 = true := by decide +kernel
theorem fc49_c2 : (col fc49 2).Perm (levels 49) := by decide +kernel
theorem fc49_g2 : rowOK (gramRow fc49 2 40) 2 40 = true := by decide +kernel
theorem fc49_c3 : (col fc49 3).Perm (levels 49) := by decide +kernel
theorem fc49_g3 : rowOK (gramRow fc49 3 40) 3 40 = true := by decide +kernel
theorem fc49_c4 : (col fc49 4).Perm (levels 49) := by decide +kernel
theorem fc49_g4 : rowOK (gramRow fc49 4 40) 4 40 = true := by decide +kernel
theorem fc49_c5 : (col fc49 5).Perm (levels 49) := by decide +kernel
theorem fc49_g5 : rowOK (gramRow fc49 5 40) 5 40 = true := by decide +kernel
theorem fc49_c6 : (col fc49 6).Perm (levels 49) := by decide +kernel
theorem fc49_g6 : rowOK (gramRow fc49 6 40) 6 40 = true := by decide +kernel
theorem fc49_c7 : (col fc49 7).Perm (levels 49) := by decide +kernel
theorem fc49_g7 : rowOK (gramRow fc49 7 40) 7 40 = true := by decide +kernel
theorem fc49_c8 : (col fc49 8).Perm (levels 49) := by decide +kernel
theorem fc49_g8 : rowOK (gramRow fc49 8 40) 8 40 = true := by decide +kernel
theorem fc49_c9 : (col fc49 9).Perm (levels 49) := by decide +kernel
theorem fc49_g9 : rowOK (gramRow fc49 9 40) 9 40 = true := by decide +kernel

end OLH
