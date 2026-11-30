import FC60_d

/-! Columns 0–9 of the 60-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc60_c0 : (col fc60 0).Perm (levels 60) := by decide +kernel
theorem fc60_g0 : rowOK (gramRow fc60 0 52) 0 52 = true := by decide +kernel
theorem fc60_c1 : (col fc60 1).Perm (levels 60) := by decide +kernel
theorem fc60_g1 : rowOK (gramRow fc60 1 52) 1 52 = true := by decide +kernel
theorem fc60_c2 : (col fc60 2).Perm (levels 60) := by decide +kernel
theorem fc60_g2 : rowOK (gramRow fc60 2 52) 2 52 = true := by decide +kernel
theorem fc60_c3 : (col fc60 3).Perm (levels 60) := by decide +kernel
theorem fc60_g3 : rowOK (gramRow fc60 3 52) 3 52 = true := by decide +kernel
theorem fc60_c4 : (col fc60 4).Perm (levels 60) := by decide +kernel
theorem fc60_g4 : rowOK (gramRow fc60 4 52) 4 52 = true := by decide +kernel
theorem fc60_c5 : (col fc60 5).Perm (levels 60) := by decide +kernel
theorem fc60_g5 : rowOK (gramRow fc60 5 52) 5 52 = true := by decide +kernel
theorem fc60_c6 : (col fc60 6).Perm (levels 60) := by decide +kernel
theorem fc60_g6 : rowOK (gramRow fc60 6 52) 6 52 = true := by decide +kernel
theorem fc60_c7 : (col fc60 7).Perm (levels 60) := by decide +kernel
theorem fc60_g7 : rowOK (gramRow fc60 7 52) 7 52 = true := by decide +kernel
theorem fc60_c8 : (col fc60 8).Perm (levels 60) := by decide +kernel
theorem fc60_g8 : rowOK (gramRow fc60 8 52) 8 52 = true := by decide +kernel
theorem fc60_c9 : (col fc60 9).Perm (levels 60) := by decide +kernel
theorem fc60_g9 : rowOK (gramRow fc60 9 52) 9 52 = true := by decide +kernel

end OLH
