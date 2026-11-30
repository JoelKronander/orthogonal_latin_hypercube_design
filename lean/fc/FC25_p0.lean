import FC25_d

/-! Columns 0–9 of the 25-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc25_c0 : (col fc25 0).Perm (levels 25) := by decide +kernel
theorem fc25_g0 : rowOK (gramRow fc25 0 16) 0 16 = true := by decide +kernel
theorem fc25_c1 : (col fc25 1).Perm (levels 25) := by decide +kernel
theorem fc25_g1 : rowOK (gramRow fc25 1 16) 1 16 = true := by decide +kernel
theorem fc25_c2 : (col fc25 2).Perm (levels 25) := by decide +kernel
theorem fc25_g2 : rowOK (gramRow fc25 2 16) 2 16 = true := by decide +kernel
theorem fc25_c3 : (col fc25 3).Perm (levels 25) := by decide +kernel
theorem fc25_g3 : rowOK (gramRow fc25 3 16) 3 16 = true := by decide +kernel
theorem fc25_c4 : (col fc25 4).Perm (levels 25) := by decide +kernel
theorem fc25_g4 : rowOK (gramRow fc25 4 16) 4 16 = true := by decide +kernel
theorem fc25_c5 : (col fc25 5).Perm (levels 25) := by decide +kernel
theorem fc25_g5 : rowOK (gramRow fc25 5 16) 5 16 = true := by decide +kernel
theorem fc25_c6 : (col fc25 6).Perm (levels 25) := by decide +kernel
theorem fc25_g6 : rowOK (gramRow fc25 6 16) 6 16 = true := by decide +kernel
theorem fc25_c7 : (col fc25 7).Perm (levels 25) := by decide +kernel
theorem fc25_g7 : rowOK (gramRow fc25 7 16) 7 16 = true := by decide +kernel
theorem fc25_c8 : (col fc25 8).Perm (levels 25) := by decide +kernel
theorem fc25_g8 : rowOK (gramRow fc25 8 16) 8 16 = true := by decide +kernel
theorem fc25_c9 : (col fc25 9).Perm (levels 25) := by decide +kernel
theorem fc25_g9 : rowOK (gramRow fc25 9 16) 9 16 = true := by decide +kernel

end OLH
