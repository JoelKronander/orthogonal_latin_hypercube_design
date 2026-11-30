import FC40_d

/-! Columns 0–9 of the 40-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc40_c0 : (col fc40 0).Perm (levels 40) := by decide +kernel
theorem fc40_g0 : rowOK (gramRow fc40 0 36) 0 36 = true := by decide +kernel
theorem fc40_c1 : (col fc40 1).Perm (levels 40) := by decide +kernel
theorem fc40_g1 : rowOK (gramRow fc40 1 36) 1 36 = true := by decide +kernel
theorem fc40_c2 : (col fc40 2).Perm (levels 40) := by decide +kernel
theorem fc40_g2 : rowOK (gramRow fc40 2 36) 2 36 = true := by decide +kernel
theorem fc40_c3 : (col fc40 3).Perm (levels 40) := by decide +kernel
theorem fc40_g3 : rowOK (gramRow fc40 3 36) 3 36 = true := by decide +kernel
theorem fc40_c4 : (col fc40 4).Perm (levels 40) := by decide +kernel
theorem fc40_g4 : rowOK (gramRow fc40 4 36) 4 36 = true := by decide +kernel
theorem fc40_c5 : (col fc40 5).Perm (levels 40) := by decide +kernel
theorem fc40_g5 : rowOK (gramRow fc40 5 36) 5 36 = true := by decide +kernel
theorem fc40_c6 : (col fc40 6).Perm (levels 40) := by decide +kernel
theorem fc40_g6 : rowOK (gramRow fc40 6 36) 6 36 = true := by decide +kernel
theorem fc40_c7 : (col fc40 7).Perm (levels 40) := by decide +kernel
theorem fc40_g7 : rowOK (gramRow fc40 7 36) 7 36 = true := by decide +kernel
theorem fc40_c8 : (col fc40 8).Perm (levels 40) := by decide +kernel
theorem fc40_g8 : rowOK (gramRow fc40 8 36) 8 36 = true := by decide +kernel
theorem fc40_c9 : (col fc40 9).Perm (levels 40) := by decide +kernel
theorem fc40_g9 : rowOK (gramRow fc40 9 36) 9 36 = true := by decide +kernel

end OLH
