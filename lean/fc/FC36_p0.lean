import FC36_d

/-! Columns 0–9 of the 36-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc36_c0 : (col fc36 0).Perm (levels 36) := by decide +kernel
theorem fc36_g0 : rowOK (gramRow fc36 0 28) 0 28 = true := by decide +kernel
theorem fc36_c1 : (col fc36 1).Perm (levels 36) := by decide +kernel
theorem fc36_g1 : rowOK (gramRow fc36 1 28) 1 28 = true := by decide +kernel
theorem fc36_c2 : (col fc36 2).Perm (levels 36) := by decide +kernel
theorem fc36_g2 : rowOK (gramRow fc36 2 28) 2 28 = true := by decide +kernel
theorem fc36_c3 : (col fc36 3).Perm (levels 36) := by decide +kernel
theorem fc36_g3 : rowOK (gramRow fc36 3 28) 3 28 = true := by decide +kernel
theorem fc36_c4 : (col fc36 4).Perm (levels 36) := by decide +kernel
theorem fc36_g4 : rowOK (gramRow fc36 4 28) 4 28 = true := by decide +kernel
theorem fc36_c5 : (col fc36 5).Perm (levels 36) := by decide +kernel
theorem fc36_g5 : rowOK (gramRow fc36 5 28) 5 28 = true := by decide +kernel
theorem fc36_c6 : (col fc36 6).Perm (levels 36) := by decide +kernel
theorem fc36_g6 : rowOK (gramRow fc36 6 28) 6 28 = true := by decide +kernel
theorem fc36_c7 : (col fc36 7).Perm (levels 36) := by decide +kernel
theorem fc36_g7 : rowOK (gramRow fc36 7 28) 7 28 = true := by decide +kernel
theorem fc36_c8 : (col fc36 8).Perm (levels 36) := by decide +kernel
theorem fc36_g8 : rowOK (gramRow fc36 8 28) 8 28 = true := by decide +kernel
theorem fc36_c9 : (col fc36 9).Perm (levels 36) := by decide +kernel
theorem fc36_g9 : rowOK (gramRow fc36 9 28) 9 28 = true := by decide +kernel

end OLH
