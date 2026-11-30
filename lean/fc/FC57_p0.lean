import FC57_d

/-! Columns 0–9 of the 57-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc57_c0 : (col fc57 0).Perm (levels 57) := by decide +kernel
theorem fc57_g0 : rowOK (gramRow fc57 0 52) 0 52 = true := by decide +kernel
theorem fc57_c1 : (col fc57 1).Perm (levels 57) := by decide +kernel
theorem fc57_g1 : rowOK (gramRow fc57 1 52) 1 52 = true := by decide +kernel
theorem fc57_c2 : (col fc57 2).Perm (levels 57) := by decide +kernel
theorem fc57_g2 : rowOK (gramRow fc57 2 52) 2 52 = true := by decide +kernel
theorem fc57_c3 : (col fc57 3).Perm (levels 57) := by decide +kernel
theorem fc57_g3 : rowOK (gramRow fc57 3 52) 3 52 = true := by decide +kernel
theorem fc57_c4 : (col fc57 4).Perm (levels 57) := by decide +kernel
theorem fc57_g4 : rowOK (gramRow fc57 4 52) 4 52 = true := by decide +kernel
theorem fc57_c5 : (col fc57 5).Perm (levels 57) := by decide +kernel
theorem fc57_g5 : rowOK (gramRow fc57 5 52) 5 52 = true := by decide +kernel
theorem fc57_c6 : (col fc57 6).Perm (levels 57) := by decide +kernel
theorem fc57_g6 : rowOK (gramRow fc57 6 52) 6 52 = true := by decide +kernel
theorem fc57_c7 : (col fc57 7).Perm (levels 57) := by decide +kernel
theorem fc57_g7 : rowOK (gramRow fc57 7 52) 7 52 = true := by decide +kernel
theorem fc57_c8 : (col fc57 8).Perm (levels 57) := by decide +kernel
theorem fc57_g8 : rowOK (gramRow fc57 8 52) 8 52 = true := by decide +kernel
theorem fc57_c9 : (col fc57 9).Perm (levels 57) := by decide +kernel
theorem fc57_g9 : rowOK (gramRow fc57 9 52) 9 52 = true := by decide +kernel

end OLH
