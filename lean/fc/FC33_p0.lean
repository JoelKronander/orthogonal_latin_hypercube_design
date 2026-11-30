import FC33_d

/-! Columns 0–9 of the 33-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc33_c0 : (col fc33 0).Perm (levels 33) := by decide +kernel
theorem fc33_g0 : rowOK (gramRow fc33 0 28) 0 28 = true := by decide +kernel
theorem fc33_c1 : (col fc33 1).Perm (levels 33) := by decide +kernel
theorem fc33_g1 : rowOK (gramRow fc33 1 28) 1 28 = true := by decide +kernel
theorem fc33_c2 : (col fc33 2).Perm (levels 33) := by decide +kernel
theorem fc33_g2 : rowOK (gramRow fc33 2 28) 2 28 = true := by decide +kernel
theorem fc33_c3 : (col fc33 3).Perm (levels 33) := by decide +kernel
theorem fc33_g3 : rowOK (gramRow fc33 3 28) 3 28 = true := by decide +kernel
theorem fc33_c4 : (col fc33 4).Perm (levels 33) := by decide +kernel
theorem fc33_g4 : rowOK (gramRow fc33 4 28) 4 28 = true := by decide +kernel
theorem fc33_c5 : (col fc33 5).Perm (levels 33) := by decide +kernel
theorem fc33_g5 : rowOK (gramRow fc33 5 28) 5 28 = true := by decide +kernel
theorem fc33_c6 : (col fc33 6).Perm (levels 33) := by decide +kernel
theorem fc33_g6 : rowOK (gramRow fc33 6 28) 6 28 = true := by decide +kernel
theorem fc33_c7 : (col fc33 7).Perm (levels 33) := by decide +kernel
theorem fc33_g7 : rowOK (gramRow fc33 7 28) 7 28 = true := by decide +kernel
theorem fc33_c8 : (col fc33 8).Perm (levels 33) := by decide +kernel
theorem fc33_g8 : rowOK (gramRow fc33 8 28) 8 28 = true := by decide +kernel
theorem fc33_c9 : (col fc33 9).Perm (levels 33) := by decide +kernel
theorem fc33_g9 : rowOK (gramRow fc33 9 28) 9 28 = true := by decide +kernel

end OLH
