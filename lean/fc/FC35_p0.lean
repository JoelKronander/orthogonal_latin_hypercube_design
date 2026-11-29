import FC35_d

/-! Columns 0–9 of the 35-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc35_c0 : (col fc35 0).Perm (levels 35) := by decide +kernel
theorem fc35_g0 : rowOK (gramRow fc35 0 28) 0 28 = true := by decide +kernel
theorem fc35_c1 : (col fc35 1).Perm (levels 35) := by decide +kernel
theorem fc35_g1 : rowOK (gramRow fc35 1 28) 1 28 = true := by decide +kernel
theorem fc35_c2 : (col fc35 2).Perm (levels 35) := by decide +kernel
theorem fc35_g2 : rowOK (gramRow fc35 2 28) 2 28 = true := by decide +kernel
theorem fc35_c3 : (col fc35 3).Perm (levels 35) := by decide +kernel
theorem fc35_g3 : rowOK (gramRow fc35 3 28) 3 28 = true := by decide +kernel
theorem fc35_c4 : (col fc35 4).Perm (levels 35) := by decide +kernel
theorem fc35_g4 : rowOK (gramRow fc35 4 28) 4 28 = true := by decide +kernel
theorem fc35_c5 : (col fc35 5).Perm (levels 35) := by decide +kernel
theorem fc35_g5 : rowOK (gramRow fc35 5 28) 5 28 = true := by decide +kernel
theorem fc35_c6 : (col fc35 6).Perm (levels 35) := by decide +kernel
theorem fc35_g6 : rowOK (gramRow fc35 6 28) 6 28 = true := by decide +kernel
theorem fc35_c7 : (col fc35 7).Perm (levels 35) := by decide +kernel
theorem fc35_g7 : rowOK (gramRow fc35 7 28) 7 28 = true := by decide +kernel
theorem fc35_c8 : (col fc35 8).Perm (levels 35) := by decide +kernel
theorem fc35_g8 : rowOK (gramRow fc35 8 28) 8 28 = true := by decide +kernel
theorem fc35_c9 : (col fc35 9).Perm (levels 35) := by decide +kernel
theorem fc35_g9 : rowOK (gramRow fc35 9 28) 9 28 = true := by decide +kernel

end OLH
