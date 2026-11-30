import FC39_d

/-! Columns 0–9 of the 39-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc39_c0 : (col fc39 0).Perm (levels 39) := by decide +kernel
theorem fc39_g0 : rowOK (gramRow fc39 0 32) 0 32 = true := by decide +kernel
theorem fc39_c1 : (col fc39 1).Perm (levels 39) := by decide +kernel
theorem fc39_g1 : rowOK (gramRow fc39 1 32) 1 32 = true := by decide +kernel
theorem fc39_c2 : (col fc39 2).Perm (levels 39) := by decide +kernel
theorem fc39_g2 : rowOK (gramRow fc39 2 32) 2 32 = true := by decide +kernel
theorem fc39_c3 : (col fc39 3).Perm (levels 39) := by decide +kernel
theorem fc39_g3 : rowOK (gramRow fc39 3 32) 3 32 = true := by decide +kernel
theorem fc39_c4 : (col fc39 4).Perm (levels 39) := by decide +kernel
theorem fc39_g4 : rowOK (gramRow fc39 4 32) 4 32 = true := by decide +kernel
theorem fc39_c5 : (col fc39 5).Perm (levels 39) := by decide +kernel
theorem fc39_g5 : rowOK (gramRow fc39 5 32) 5 32 = true := by decide +kernel
theorem fc39_c6 : (col fc39 6).Perm (levels 39) := by decide +kernel
theorem fc39_g6 : rowOK (gramRow fc39 6 32) 6 32 = true := by decide +kernel
theorem fc39_c7 : (col fc39 7).Perm (levels 39) := by decide +kernel
theorem fc39_g7 : rowOK (gramRow fc39 7 32) 7 32 = true := by decide +kernel
theorem fc39_c8 : (col fc39 8).Perm (levels 39) := by decide +kernel
theorem fc39_g8 : rowOK (gramRow fc39 8 32) 8 32 = true := by decide +kernel
theorem fc39_c9 : (col fc39 9).Perm (levels 39) := by decide +kernel
theorem fc39_g9 : rowOK (gramRow fc39 9 32) 9 32 = true := by decide +kernel

end OLH
