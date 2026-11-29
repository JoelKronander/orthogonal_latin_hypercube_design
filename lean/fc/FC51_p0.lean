import FC51_d

/-! Columns 0–9 of the 51-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc51_c0 : (col fc51 0).Perm (levels 51) := by decide +kernel
theorem fc51_g0 : rowOK (gramRow fc51 0 44) 0 44 = true := by decide +kernel
theorem fc51_c1 : (col fc51 1).Perm (levels 51) := by decide +kernel
theorem fc51_g1 : rowOK (gramRow fc51 1 44) 1 44 = true := by decide +kernel
theorem fc51_c2 : (col fc51 2).Perm (levels 51) := by decide +kernel
theorem fc51_g2 : rowOK (gramRow fc51 2 44) 2 44 = true := by decide +kernel
theorem fc51_c3 : (col fc51 3).Perm (levels 51) := by decide +kernel
theorem fc51_g3 : rowOK (gramRow fc51 3 44) 3 44 = true := by decide +kernel
theorem fc51_c4 : (col fc51 4).Perm (levels 51) := by decide +kernel
theorem fc51_g4 : rowOK (gramRow fc51 4 44) 4 44 = true := by decide +kernel
theorem fc51_c5 : (col fc51 5).Perm (levels 51) := by decide +kernel
theorem fc51_g5 : rowOK (gramRow fc51 5 44) 5 44 = true := by decide +kernel
theorem fc51_c6 : (col fc51 6).Perm (levels 51) := by decide +kernel
theorem fc51_g6 : rowOK (gramRow fc51 6 44) 6 44 = true := by decide +kernel
theorem fc51_c7 : (col fc51 7).Perm (levels 51) := by decide +kernel
theorem fc51_g7 : rowOK (gramRow fc51 7 44) 7 44 = true := by decide +kernel
theorem fc51_c8 : (col fc51 8).Perm (levels 51) := by decide +kernel
theorem fc51_g8 : rowOK (gramRow fc51 8 44) 8 44 = true := by decide +kernel
theorem fc51_c9 : (col fc51 9).Perm (levels 51) := by decide +kernel
theorem fc51_g9 : rowOK (gramRow fc51 9 44) 9 44 = true := by decide +kernel

end OLH
