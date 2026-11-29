import FC32_d

/-! Columns 0–9 of the 32-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc32_c0 : (col fc32 0).Perm (levels 32) := by decide +kernel
theorem fc32_g0 : rowOK (gramRow fc32 0 28) 0 28 = true := by decide +kernel
theorem fc32_c1 : (col fc32 1).Perm (levels 32) := by decide +kernel
theorem fc32_g1 : rowOK (gramRow fc32 1 28) 1 28 = true := by decide +kernel
theorem fc32_c2 : (col fc32 2).Perm (levels 32) := by decide +kernel
theorem fc32_g2 : rowOK (gramRow fc32 2 28) 2 28 = true := by decide +kernel
theorem fc32_c3 : (col fc32 3).Perm (levels 32) := by decide +kernel
theorem fc32_g3 : rowOK (gramRow fc32 3 28) 3 28 = true := by decide +kernel
theorem fc32_c4 : (col fc32 4).Perm (levels 32) := by decide +kernel
theorem fc32_g4 : rowOK (gramRow fc32 4 28) 4 28 = true := by decide +kernel
theorem fc32_c5 : (col fc32 5).Perm (levels 32) := by decide +kernel
theorem fc32_g5 : rowOK (gramRow fc32 5 28) 5 28 = true := by decide +kernel
theorem fc32_c6 : (col fc32 6).Perm (levels 32) := by decide +kernel
theorem fc32_g6 : rowOK (gramRow fc32 6 28) 6 28 = true := by decide +kernel
theorem fc32_c7 : (col fc32 7).Perm (levels 32) := by decide +kernel
theorem fc32_g7 : rowOK (gramRow fc32 7 28) 7 28 = true := by decide +kernel
theorem fc32_c8 : (col fc32 8).Perm (levels 32) := by decide +kernel
theorem fc32_g8 : rowOK (gramRow fc32 8 28) 8 28 = true := by decide +kernel
theorem fc32_c9 : (col fc32 9).Perm (levels 32) := by decide +kernel
theorem fc32_g9 : rowOK (gramRow fc32 9 28) 9 28 = true := by decide +kernel

end OLH
