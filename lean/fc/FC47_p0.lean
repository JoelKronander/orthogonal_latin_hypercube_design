import FC47_d

/-! Columns 0–9 of the 47-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc47_c0 : (col fc47 0).Perm (levels 47) := by decide +kernel
theorem fc47_g0 : rowOK (gramRow fc47 0 40) 0 40 = true := by decide +kernel
theorem fc47_c1 : (col fc47 1).Perm (levels 47) := by decide +kernel
theorem fc47_g1 : rowOK (gramRow fc47 1 40) 1 40 = true := by decide +kernel
theorem fc47_c2 : (col fc47 2).Perm (levels 47) := by decide +kernel
theorem fc47_g2 : rowOK (gramRow fc47 2 40) 2 40 = true := by decide +kernel
theorem fc47_c3 : (col fc47 3).Perm (levels 47) := by decide +kernel
theorem fc47_g3 : rowOK (gramRow fc47 3 40) 3 40 = true := by decide +kernel
theorem fc47_c4 : (col fc47 4).Perm (levels 47) := by decide +kernel
theorem fc47_g4 : rowOK (gramRow fc47 4 40) 4 40 = true := by decide +kernel
theorem fc47_c5 : (col fc47 5).Perm (levels 47) := by decide +kernel
theorem fc47_g5 : rowOK (gramRow fc47 5 40) 5 40 = true := by decide +kernel
theorem fc47_c6 : (col fc47 6).Perm (levels 47) := by decide +kernel
theorem fc47_g6 : rowOK (gramRow fc47 6 40) 6 40 = true := by decide +kernel
theorem fc47_c7 : (col fc47 7).Perm (levels 47) := by decide +kernel
theorem fc47_g7 : rowOK (gramRow fc47 7 40) 7 40 = true := by decide +kernel
theorem fc47_c8 : (col fc47 8).Perm (levels 47) := by decide +kernel
theorem fc47_g8 : rowOK (gramRow fc47 8 40) 8 40 = true := by decide +kernel
theorem fc47_c9 : (col fc47 9).Perm (levels 47) := by decide +kernel
theorem fc47_g9 : rowOK (gramRow fc47 9 40) 9 40 = true := by decide +kernel

end OLH
