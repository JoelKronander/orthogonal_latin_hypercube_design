import FC37_d

/-! Columns 0–9 of the 37-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc37_c0 : (col fc37 0).Perm (levels 37) := by decide +kernel
theorem fc37_g0 : rowOK (gramRow fc37 0 28) 0 28 = true := by decide +kernel
theorem fc37_c1 : (col fc37 1).Perm (levels 37) := by decide +kernel
theorem fc37_g1 : rowOK (gramRow fc37 1 28) 1 28 = true := by decide +kernel
theorem fc37_c2 : (col fc37 2).Perm (levels 37) := by decide +kernel
theorem fc37_g2 : rowOK (gramRow fc37 2 28) 2 28 = true := by decide +kernel
theorem fc37_c3 : (col fc37 3).Perm (levels 37) := by decide +kernel
theorem fc37_g3 : rowOK (gramRow fc37 3 28) 3 28 = true := by decide +kernel
theorem fc37_c4 : (col fc37 4).Perm (levels 37) := by decide +kernel
theorem fc37_g4 : rowOK (gramRow fc37 4 28) 4 28 = true := by decide +kernel
theorem fc37_c5 : (col fc37 5).Perm (levels 37) := by decide +kernel
theorem fc37_g5 : rowOK (gramRow fc37 5 28) 5 28 = true := by decide +kernel
theorem fc37_c6 : (col fc37 6).Perm (levels 37) := by decide +kernel
theorem fc37_g6 : rowOK (gramRow fc37 6 28) 6 28 = true := by decide +kernel
theorem fc37_c7 : (col fc37 7).Perm (levels 37) := by decide +kernel
theorem fc37_g7 : rowOK (gramRow fc37 7 28) 7 28 = true := by decide +kernel
theorem fc37_c8 : (col fc37 8).Perm (levels 37) := by decide +kernel
theorem fc37_g8 : rowOK (gramRow fc37 8 28) 8 28 = true := by decide +kernel
theorem fc37_c9 : (col fc37 9).Perm (levels 37) := by decide +kernel
theorem fc37_g9 : rowOK (gramRow fc37 9 28) 9 28 = true := by decide +kernel

end OLH
