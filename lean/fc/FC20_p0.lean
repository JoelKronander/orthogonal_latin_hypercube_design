import FC20_d

/-! Columns 0–9 of the 20-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc20_c0 : (col fc20 0).Perm (levels 20) := by decide +kernel
theorem fc20_g0 : rowOK (gramRow fc20 0 12) 0 12 = true := by decide +kernel
theorem fc20_c1 : (col fc20 1).Perm (levels 20) := by decide +kernel
theorem fc20_g1 : rowOK (gramRow fc20 1 12) 1 12 = true := by decide +kernel
theorem fc20_c2 : (col fc20 2).Perm (levels 20) := by decide +kernel
theorem fc20_g2 : rowOK (gramRow fc20 2 12) 2 12 = true := by decide +kernel
theorem fc20_c3 : (col fc20 3).Perm (levels 20) := by decide +kernel
theorem fc20_g3 : rowOK (gramRow fc20 3 12) 3 12 = true := by decide +kernel
theorem fc20_c4 : (col fc20 4).Perm (levels 20) := by decide +kernel
theorem fc20_g4 : rowOK (gramRow fc20 4 12) 4 12 = true := by decide +kernel
theorem fc20_c5 : (col fc20 5).Perm (levels 20) := by decide +kernel
theorem fc20_g5 : rowOK (gramRow fc20 5 12) 5 12 = true := by decide +kernel
theorem fc20_c6 : (col fc20 6).Perm (levels 20) := by decide +kernel
theorem fc20_g6 : rowOK (gramRow fc20 6 12) 6 12 = true := by decide +kernel
theorem fc20_c7 : (col fc20 7).Perm (levels 20) := by decide +kernel
theorem fc20_g7 : rowOK (gramRow fc20 7 12) 7 12 = true := by decide +kernel
theorem fc20_c8 : (col fc20 8).Perm (levels 20) := by decide +kernel
theorem fc20_g8 : rowOK (gramRow fc20 8 12) 8 12 = true := by decide +kernel
theorem fc20_c9 : (col fc20 9).Perm (levels 20) := by decide +kernel
theorem fc20_g9 : rowOK (gramRow fc20 9 12) 9 12 = true := by decide +kernel

end OLH
