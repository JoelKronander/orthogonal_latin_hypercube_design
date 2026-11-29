import FC52_d

/-! Columns 0–9 of the 52-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc52_c0 : (col fc52 0).Perm (levels 52) := by decide +kernel
theorem fc52_g0 : rowOK (gramRow fc52 0 48) 0 48 = true := by decide +kernel
theorem fc52_c1 : (col fc52 1).Perm (levels 52) := by decide +kernel
theorem fc52_g1 : rowOK (gramRow fc52 1 48) 1 48 = true := by decide +kernel
theorem fc52_c2 : (col fc52 2).Perm (levels 52) := by decide +kernel
theorem fc52_g2 : rowOK (gramRow fc52 2 48) 2 48 = true := by decide +kernel
theorem fc52_c3 : (col fc52 3).Perm (levels 52) := by decide +kernel
theorem fc52_g3 : rowOK (gramRow fc52 3 48) 3 48 = true := by decide +kernel
theorem fc52_c4 : (col fc52 4).Perm (levels 52) := by decide +kernel
theorem fc52_g4 : rowOK (gramRow fc52 4 48) 4 48 = true := by decide +kernel
theorem fc52_c5 : (col fc52 5).Perm (levels 52) := by decide +kernel
theorem fc52_g5 : rowOK (gramRow fc52 5 48) 5 48 = true := by decide +kernel
theorem fc52_c6 : (col fc52 6).Perm (levels 52) := by decide +kernel
theorem fc52_g6 : rowOK (gramRow fc52 6 48) 6 48 = true := by decide +kernel
theorem fc52_c7 : (col fc52 7).Perm (levels 52) := by decide +kernel
theorem fc52_g7 : rowOK (gramRow fc52 7 48) 7 48 = true := by decide +kernel
theorem fc52_c8 : (col fc52 8).Perm (levels 52) := by decide +kernel
theorem fc52_g8 : rowOK (gramRow fc52 8 48) 8 48 = true := by decide +kernel
theorem fc52_c9 : (col fc52 9).Perm (levels 52) := by decide +kernel
theorem fc52_g9 : rowOK (gramRow fc52 9 48) 9 48 = true := by decide +kernel

end OLH
