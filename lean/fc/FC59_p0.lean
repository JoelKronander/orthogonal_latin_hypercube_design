import FC59_d

/-! Columns 0–9 of the 59-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc59_c0 : (col fc59 0).Perm (levels 59) := by decide +kernel
theorem fc59_g0 : rowOK (gramRow fc59 0 48) 0 48 = true := by decide +kernel
theorem fc59_c1 : (col fc59 1).Perm (levels 59) := by decide +kernel
theorem fc59_g1 : rowOK (gramRow fc59 1 48) 1 48 = true := by decide +kernel
theorem fc59_c2 : (col fc59 2).Perm (levels 59) := by decide +kernel
theorem fc59_g2 : rowOK (gramRow fc59 2 48) 2 48 = true := by decide +kernel
theorem fc59_c3 : (col fc59 3).Perm (levels 59) := by decide +kernel
theorem fc59_g3 : rowOK (gramRow fc59 3 48) 3 48 = true := by decide +kernel
theorem fc59_c4 : (col fc59 4).Perm (levels 59) := by decide +kernel
theorem fc59_g4 : rowOK (gramRow fc59 4 48) 4 48 = true := by decide +kernel
theorem fc59_c5 : (col fc59 5).Perm (levels 59) := by decide +kernel
theorem fc59_g5 : rowOK (gramRow fc59 5 48) 5 48 = true := by decide +kernel
theorem fc59_c6 : (col fc59 6).Perm (levels 59) := by decide +kernel
theorem fc59_g6 : rowOK (gramRow fc59 6 48) 6 48 = true := by decide +kernel
theorem fc59_c7 : (col fc59 7).Perm (levels 59) := by decide +kernel
theorem fc59_g7 : rowOK (gramRow fc59 7 48) 7 48 = true := by decide +kernel
theorem fc59_c8 : (col fc59 8).Perm (levels 59) := by decide +kernel
theorem fc59_g8 : rowOK (gramRow fc59 8 48) 8 48 = true := by decide +kernel
theorem fc59_c9 : (col fc59 9).Perm (levels 59) := by decide +kernel
theorem fc59_g9 : rowOK (gramRow fc59 9 48) 9 48 = true := by decide +kernel

end OLH
