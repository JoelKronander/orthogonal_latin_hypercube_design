import FC21_d

/-! Columns 0–9 of the 21-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc21_c0 : (col fc21 0).Perm (levels 21) := by decide +kernel
theorem fc21_g0 : rowOK (gramRow fc21 0 12) 0 12 = true := by decide +kernel
theorem fc21_c1 : (col fc21 1).Perm (levels 21) := by decide +kernel
theorem fc21_g1 : rowOK (gramRow fc21 1 12) 1 12 = true := by decide +kernel
theorem fc21_c2 : (col fc21 2).Perm (levels 21) := by decide +kernel
theorem fc21_g2 : rowOK (gramRow fc21 2 12) 2 12 = true := by decide +kernel
theorem fc21_c3 : (col fc21 3).Perm (levels 21) := by decide +kernel
theorem fc21_g3 : rowOK (gramRow fc21 3 12) 3 12 = true := by decide +kernel
theorem fc21_c4 : (col fc21 4).Perm (levels 21) := by decide +kernel
theorem fc21_g4 : rowOK (gramRow fc21 4 12) 4 12 = true := by decide +kernel
theorem fc21_c5 : (col fc21 5).Perm (levels 21) := by decide +kernel
theorem fc21_g5 : rowOK (gramRow fc21 5 12) 5 12 = true := by decide +kernel
theorem fc21_c6 : (col fc21 6).Perm (levels 21) := by decide +kernel
theorem fc21_g6 : rowOK (gramRow fc21 6 12) 6 12 = true := by decide +kernel
theorem fc21_c7 : (col fc21 7).Perm (levels 21) := by decide +kernel
theorem fc21_g7 : rowOK (gramRow fc21 7 12) 7 12 = true := by decide +kernel
theorem fc21_c8 : (col fc21 8).Perm (levels 21) := by decide +kernel
theorem fc21_g8 : rowOK (gramRow fc21 8 12) 8 12 = true := by decide +kernel
theorem fc21_c9 : (col fc21 9).Perm (levels 21) := by decide +kernel
theorem fc21_g9 : rowOK (gramRow fc21 9 12) 9 12 = true := by decide +kernel

end OLH
