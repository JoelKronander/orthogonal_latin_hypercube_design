import FC41_d

/-! Columns 0–9 of the 41-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc41_c0 : (col fc41 0).Perm (levels 41) := by decide +kernel
theorem fc41_g0 : rowOK (gramRow fc41 0 36) 0 36 = true := by decide +kernel
theorem fc41_c1 : (col fc41 1).Perm (levels 41) := by decide +kernel
theorem fc41_g1 : rowOK (gramRow fc41 1 36) 1 36 = true := by decide +kernel
theorem fc41_c2 : (col fc41 2).Perm (levels 41) := by decide +kernel
theorem fc41_g2 : rowOK (gramRow fc41 2 36) 2 36 = true := by decide +kernel
theorem fc41_c3 : (col fc41 3).Perm (levels 41) := by decide +kernel
theorem fc41_g3 : rowOK (gramRow fc41 3 36) 3 36 = true := by decide +kernel
theorem fc41_c4 : (col fc41 4).Perm (levels 41) := by decide +kernel
theorem fc41_g4 : rowOK (gramRow fc41 4 36) 4 36 = true := by decide +kernel
theorem fc41_c5 : (col fc41 5).Perm (levels 41) := by decide +kernel
theorem fc41_g5 : rowOK (gramRow fc41 5 36) 5 36 = true := by decide +kernel
theorem fc41_c6 : (col fc41 6).Perm (levels 41) := by decide +kernel
theorem fc41_g6 : rowOK (gramRow fc41 6 36) 6 36 = true := by decide +kernel
theorem fc41_c7 : (col fc41 7).Perm (levels 41) := by decide +kernel
theorem fc41_g7 : rowOK (gramRow fc41 7 36) 7 36 = true := by decide +kernel
theorem fc41_c8 : (col fc41 8).Perm (levels 41) := by decide +kernel
theorem fc41_g8 : rowOK (gramRow fc41 8 36) 8 36 = true := by decide +kernel
theorem fc41_c9 : (col fc41 9).Perm (levels 41) := by decide +kernel
theorem fc41_g9 : rowOK (gramRow fc41 9 36) 9 36 = true := by decide +kernel

end OLH
