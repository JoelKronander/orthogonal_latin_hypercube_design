import FC44_d

/-! Columns 0–9 of the 44-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc44_c0 : (col fc44 0).Perm (levels 44) := by decide +kernel
theorem fc44_g0 : rowOK (gramRow fc44 0 36) 0 36 = true := by decide +kernel
theorem fc44_c1 : (col fc44 1).Perm (levels 44) := by decide +kernel
theorem fc44_g1 : rowOK (gramRow fc44 1 36) 1 36 = true := by decide +kernel
theorem fc44_c2 : (col fc44 2).Perm (levels 44) := by decide +kernel
theorem fc44_g2 : rowOK (gramRow fc44 2 36) 2 36 = true := by decide +kernel
theorem fc44_c3 : (col fc44 3).Perm (levels 44) := by decide +kernel
theorem fc44_g3 : rowOK (gramRow fc44 3 36) 3 36 = true := by decide +kernel
theorem fc44_c4 : (col fc44 4).Perm (levels 44) := by decide +kernel
theorem fc44_g4 : rowOK (gramRow fc44 4 36) 4 36 = true := by decide +kernel
theorem fc44_c5 : (col fc44 5).Perm (levels 44) := by decide +kernel
theorem fc44_g5 : rowOK (gramRow fc44 5 36) 5 36 = true := by decide +kernel
theorem fc44_c6 : (col fc44 6).Perm (levels 44) := by decide +kernel
theorem fc44_g6 : rowOK (gramRow fc44 6 36) 6 36 = true := by decide +kernel
theorem fc44_c7 : (col fc44 7).Perm (levels 44) := by decide +kernel
theorem fc44_g7 : rowOK (gramRow fc44 7 36) 7 36 = true := by decide +kernel
theorem fc44_c8 : (col fc44 8).Perm (levels 44) := by decide +kernel
theorem fc44_g8 : rowOK (gramRow fc44 8 36) 8 36 = true := by decide +kernel
theorem fc44_c9 : (col fc44 9).Perm (levels 44) := by decide +kernel
theorem fc44_g9 : rowOK (gramRow fc44 9 36) 9 36 = true := by decide +kernel

end OLH
