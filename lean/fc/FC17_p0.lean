import FC17_d

/-! Columns 0–9 of the 17-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc17_c0 : (col fc17 0).Perm (levels 17) := by decide +kernel
theorem fc17_g0 : rowOK (gramRow fc17 0 12) 0 12 = true := by decide +kernel
theorem fc17_c1 : (col fc17 1).Perm (levels 17) := by decide +kernel
theorem fc17_g1 : rowOK (gramRow fc17 1 12) 1 12 = true := by decide +kernel
theorem fc17_c2 : (col fc17 2).Perm (levels 17) := by decide +kernel
theorem fc17_g2 : rowOK (gramRow fc17 2 12) 2 12 = true := by decide +kernel
theorem fc17_c3 : (col fc17 3).Perm (levels 17) := by decide +kernel
theorem fc17_g3 : rowOK (gramRow fc17 3 12) 3 12 = true := by decide +kernel
theorem fc17_c4 : (col fc17 4).Perm (levels 17) := by decide +kernel
theorem fc17_g4 : rowOK (gramRow fc17 4 12) 4 12 = true := by decide +kernel
theorem fc17_c5 : (col fc17 5).Perm (levels 17) := by decide +kernel
theorem fc17_g5 : rowOK (gramRow fc17 5 12) 5 12 = true := by decide +kernel
theorem fc17_c6 : (col fc17 6).Perm (levels 17) := by decide +kernel
theorem fc17_g6 : rowOK (gramRow fc17 6 12) 6 12 = true := by decide +kernel
theorem fc17_c7 : (col fc17 7).Perm (levels 17) := by decide +kernel
theorem fc17_g7 : rowOK (gramRow fc17 7 12) 7 12 = true := by decide +kernel
theorem fc17_c8 : (col fc17 8).Perm (levels 17) := by decide +kernel
theorem fc17_g8 : rowOK (gramRow fc17 8 12) 8 12 = true := by decide +kernel
theorem fc17_c9 : (col fc17 9).Perm (levels 17) := by decide +kernel
theorem fc17_g9 : rowOK (gramRow fc17 9 12) 9 12 = true := by decide +kernel

end OLH
