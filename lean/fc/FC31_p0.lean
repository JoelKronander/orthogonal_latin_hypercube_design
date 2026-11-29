import FC31_d

/-! Columns 0–9 of the 31-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc31_c0 : (col fc31 0).Perm (levels 31) := by decide +kernel
theorem fc31_g0 : rowOK (gramRow fc31 0 24) 0 24 = true := by decide +kernel
theorem fc31_c1 : (col fc31 1).Perm (levels 31) := by decide +kernel
theorem fc31_g1 : rowOK (gramRow fc31 1 24) 1 24 = true := by decide +kernel
theorem fc31_c2 : (col fc31 2).Perm (levels 31) := by decide +kernel
theorem fc31_g2 : rowOK (gramRow fc31 2 24) 2 24 = true := by decide +kernel
theorem fc31_c3 : (col fc31 3).Perm (levels 31) := by decide +kernel
theorem fc31_g3 : rowOK (gramRow fc31 3 24) 3 24 = true := by decide +kernel
theorem fc31_c4 : (col fc31 4).Perm (levels 31) := by decide +kernel
theorem fc31_g4 : rowOK (gramRow fc31 4 24) 4 24 = true := by decide +kernel
theorem fc31_c5 : (col fc31 5).Perm (levels 31) := by decide +kernel
theorem fc31_g5 : rowOK (gramRow fc31 5 24) 5 24 = true := by decide +kernel
theorem fc31_c6 : (col fc31 6).Perm (levels 31) := by decide +kernel
theorem fc31_g6 : rowOK (gramRow fc31 6 24) 6 24 = true := by decide +kernel
theorem fc31_c7 : (col fc31 7).Perm (levels 31) := by decide +kernel
theorem fc31_g7 : rowOK (gramRow fc31 7 24) 7 24 = true := by decide +kernel
theorem fc31_c8 : (col fc31 8).Perm (levels 31) := by decide +kernel
theorem fc31_g8 : rowOK (gramRow fc31 8 24) 8 24 = true := by decide +kernel
theorem fc31_c9 : (col fc31 9).Perm (levels 31) := by decide +kernel
theorem fc31_g9 : rowOK (gramRow fc31 9 24) 9 24 = true := by decide +kernel

end OLH
