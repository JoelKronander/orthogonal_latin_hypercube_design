import FC53_d

/-! Columns 0–9 of the 53-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc53_c0 : (col fc53 0).Perm (levels 53) := by decide +kernel
theorem fc53_g0 : rowOK (gramRow fc53 0 44) 0 44 = true := by decide +kernel
theorem fc53_c1 : (col fc53 1).Perm (levels 53) := by decide +kernel
theorem fc53_g1 : rowOK (gramRow fc53 1 44) 1 44 = true := by decide +kernel
theorem fc53_c2 : (col fc53 2).Perm (levels 53) := by decide +kernel
theorem fc53_g2 : rowOK (gramRow fc53 2 44) 2 44 = true := by decide +kernel
theorem fc53_c3 : (col fc53 3).Perm (levels 53) := by decide +kernel
theorem fc53_g3 : rowOK (gramRow fc53 3 44) 3 44 = true := by decide +kernel
theorem fc53_c4 : (col fc53 4).Perm (levels 53) := by decide +kernel
theorem fc53_g4 : rowOK (gramRow fc53 4 44) 4 44 = true := by decide +kernel
theorem fc53_c5 : (col fc53 5).Perm (levels 53) := by decide +kernel
theorem fc53_g5 : rowOK (gramRow fc53 5 44) 5 44 = true := by decide +kernel
theorem fc53_c6 : (col fc53 6).Perm (levels 53) := by decide +kernel
theorem fc53_g6 : rowOK (gramRow fc53 6 44) 6 44 = true := by decide +kernel
theorem fc53_c7 : (col fc53 7).Perm (levels 53) := by decide +kernel
theorem fc53_g7 : rowOK (gramRow fc53 7 44) 7 44 = true := by decide +kernel
theorem fc53_c8 : (col fc53 8).Perm (levels 53) := by decide +kernel
theorem fc53_g8 : rowOK (gramRow fc53 8 44) 8 44 = true := by decide +kernel
theorem fc53_c9 : (col fc53 9).Perm (levels 53) := by decide +kernel
theorem fc53_g9 : rowOK (gramRow fc53 9 44) 9 44 = true := by decide +kernel

end OLH
