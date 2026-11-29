import FC48_d

/-! Columns 0–9 of the 48-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc48_c0 : (col fc48 0).Perm (levels 48) := by decide +kernel
theorem fc48_g0 : rowOK (gramRow fc48 0 40) 0 40 = true := by decide +kernel
theorem fc48_c1 : (col fc48 1).Perm (levels 48) := by decide +kernel
theorem fc48_g1 : rowOK (gramRow fc48 1 40) 1 40 = true := by decide +kernel
theorem fc48_c2 : (col fc48 2).Perm (levels 48) := by decide +kernel
theorem fc48_g2 : rowOK (gramRow fc48 2 40) 2 40 = true := by decide +kernel
theorem fc48_c3 : (col fc48 3).Perm (levels 48) := by decide +kernel
theorem fc48_g3 : rowOK (gramRow fc48 3 40) 3 40 = true := by decide +kernel
theorem fc48_c4 : (col fc48 4).Perm (levels 48) := by decide +kernel
theorem fc48_g4 : rowOK (gramRow fc48 4 40) 4 40 = true := by decide +kernel
theorem fc48_c5 : (col fc48 5).Perm (levels 48) := by decide +kernel
theorem fc48_g5 : rowOK (gramRow fc48 5 40) 5 40 = true := by decide +kernel
theorem fc48_c6 : (col fc48 6).Perm (levels 48) := by decide +kernel
theorem fc48_g6 : rowOK (gramRow fc48 6 40) 6 40 = true := by decide +kernel
theorem fc48_c7 : (col fc48 7).Perm (levels 48) := by decide +kernel
theorem fc48_g7 : rowOK (gramRow fc48 7 40) 7 40 = true := by decide +kernel
theorem fc48_c8 : (col fc48 8).Perm (levels 48) := by decide +kernel
theorem fc48_g8 : rowOK (gramRow fc48 8 40) 8 40 = true := by decide +kernel
theorem fc48_c9 : (col fc48 9).Perm (levels 48) := by decide +kernel
theorem fc48_g9 : rowOK (gramRow fc48 9 40) 9 40 = true := by decide +kernel

end OLH
