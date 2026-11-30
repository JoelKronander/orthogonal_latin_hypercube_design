import FC56_d

/-! Columns 0–9 of the 56-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc56_c0 : (col fc56 0).Perm (levels 56) := by decide +kernel
theorem fc56_g0 : rowOK (gramRow fc56 0 52) 0 52 = true := by decide +kernel
theorem fc56_c1 : (col fc56 1).Perm (levels 56) := by decide +kernel
theorem fc56_g1 : rowOK (gramRow fc56 1 52) 1 52 = true := by decide +kernel
theorem fc56_c2 : (col fc56 2).Perm (levels 56) := by decide +kernel
theorem fc56_g2 : rowOK (gramRow fc56 2 52) 2 52 = true := by decide +kernel
theorem fc56_c3 : (col fc56 3).Perm (levels 56) := by decide +kernel
theorem fc56_g3 : rowOK (gramRow fc56 3 52) 3 52 = true := by decide +kernel
theorem fc56_c4 : (col fc56 4).Perm (levels 56) := by decide +kernel
theorem fc56_g4 : rowOK (gramRow fc56 4 52) 4 52 = true := by decide +kernel
theorem fc56_c5 : (col fc56 5).Perm (levels 56) := by decide +kernel
theorem fc56_g5 : rowOK (gramRow fc56 5 52) 5 52 = true := by decide +kernel
theorem fc56_c6 : (col fc56 6).Perm (levels 56) := by decide +kernel
theorem fc56_g6 : rowOK (gramRow fc56 6 52) 6 52 = true := by decide +kernel
theorem fc56_c7 : (col fc56 7).Perm (levels 56) := by decide +kernel
theorem fc56_g7 : rowOK (gramRow fc56 7 52) 7 52 = true := by decide +kernel
theorem fc56_c8 : (col fc56 8).Perm (levels 56) := by decide +kernel
theorem fc56_g8 : rowOK (gramRow fc56 8 52) 8 52 = true := by decide +kernel
theorem fc56_c9 : (col fc56 9).Perm (levels 56) := by decide +kernel
theorem fc56_g9 : rowOK (gramRow fc56 9 52) 9 52 = true := by decide +kernel

end OLH
