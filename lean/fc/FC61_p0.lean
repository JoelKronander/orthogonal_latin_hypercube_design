import FC61_d

/-! Columns 0–9 of the 61-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc61_c0 : (col fc61 0).Perm (levels 61) := by decide +kernel
theorem fc61_g0 : rowOK (gramRow fc61 0 52) 0 52 = true := by decide +kernel
theorem fc61_c1 : (col fc61 1).Perm (levels 61) := by decide +kernel
theorem fc61_g1 : rowOK (gramRow fc61 1 52) 1 52 = true := by decide +kernel
theorem fc61_c2 : (col fc61 2).Perm (levels 61) := by decide +kernel
theorem fc61_g2 : rowOK (gramRow fc61 2 52) 2 52 = true := by decide +kernel
theorem fc61_c3 : (col fc61 3).Perm (levels 61) := by decide +kernel
theorem fc61_g3 : rowOK (gramRow fc61 3 52) 3 52 = true := by decide +kernel
theorem fc61_c4 : (col fc61 4).Perm (levels 61) := by decide +kernel
theorem fc61_g4 : rowOK (gramRow fc61 4 52) 4 52 = true := by decide +kernel
theorem fc61_c5 : (col fc61 5).Perm (levels 61) := by decide +kernel
theorem fc61_g5 : rowOK (gramRow fc61 5 52) 5 52 = true := by decide +kernel
theorem fc61_c6 : (col fc61 6).Perm (levels 61) := by decide +kernel
theorem fc61_g6 : rowOK (gramRow fc61 6 52) 6 52 = true := by decide +kernel
theorem fc61_c7 : (col fc61 7).Perm (levels 61) := by decide +kernel
theorem fc61_g7 : rowOK (gramRow fc61 7 52) 7 52 = true := by decide +kernel
theorem fc61_c8 : (col fc61 8).Perm (levels 61) := by decide +kernel
theorem fc61_g8 : rowOK (gramRow fc61 8 52) 8 52 = true := by decide +kernel
theorem fc61_c9 : (col fc61 9).Perm (levels 61) := by decide +kernel
theorem fc61_g9 : rowOK (gramRow fc61 9 52) 9 52 = true := by decide +kernel

end OLH
