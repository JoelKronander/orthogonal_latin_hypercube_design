import FC45_d

/-! Columns 0–9 of the 45-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc45_c0 : (col fc45 0).Perm (levels 45) := by decide +kernel
theorem fc45_g0 : rowOK (gramRow fc45 0 36) 0 36 = true := by decide +kernel
theorem fc45_c1 : (col fc45 1).Perm (levels 45) := by decide +kernel
theorem fc45_g1 : rowOK (gramRow fc45 1 36) 1 36 = true := by decide +kernel
theorem fc45_c2 : (col fc45 2).Perm (levels 45) := by decide +kernel
theorem fc45_g2 : rowOK (gramRow fc45 2 36) 2 36 = true := by decide +kernel
theorem fc45_c3 : (col fc45 3).Perm (levels 45) := by decide +kernel
theorem fc45_g3 : rowOK (gramRow fc45 3 36) 3 36 = true := by decide +kernel
theorem fc45_c4 : (col fc45 4).Perm (levels 45) := by decide +kernel
theorem fc45_g4 : rowOK (gramRow fc45 4 36) 4 36 = true := by decide +kernel
theorem fc45_c5 : (col fc45 5).Perm (levels 45) := by decide +kernel
theorem fc45_g5 : rowOK (gramRow fc45 5 36) 5 36 = true := by decide +kernel
theorem fc45_c6 : (col fc45 6).Perm (levels 45) := by decide +kernel
theorem fc45_g6 : rowOK (gramRow fc45 6 36) 6 36 = true := by decide +kernel
theorem fc45_c7 : (col fc45 7).Perm (levels 45) := by decide +kernel
theorem fc45_g7 : rowOK (gramRow fc45 7 36) 7 36 = true := by decide +kernel
theorem fc45_c8 : (col fc45 8).Perm (levels 45) := by decide +kernel
theorem fc45_g8 : rowOK (gramRow fc45 8 36) 8 36 = true := by decide +kernel
theorem fc45_c9 : (col fc45 9).Perm (levels 45) := by decide +kernel
theorem fc45_g9 : rowOK (gramRow fc45 9 36) 9 36 = true := by decide +kernel

end OLH
