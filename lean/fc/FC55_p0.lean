import FC55_d

/-! Columns 0–9 of the 55-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc55_c0 : (col fc55 0).Perm (levels 55) := by decide +kernel
theorem fc55_g0 : rowOK (gramRow fc55 0 48) 0 48 = true := by decide +kernel
theorem fc55_c1 : (col fc55 1).Perm (levels 55) := by decide +kernel
theorem fc55_g1 : rowOK (gramRow fc55 1 48) 1 48 = true := by decide +kernel
theorem fc55_c2 : (col fc55 2).Perm (levels 55) := by decide +kernel
theorem fc55_g2 : rowOK (gramRow fc55 2 48) 2 48 = true := by decide +kernel
theorem fc55_c3 : (col fc55 3).Perm (levels 55) := by decide +kernel
theorem fc55_g3 : rowOK (gramRow fc55 3 48) 3 48 = true := by decide +kernel
theorem fc55_c4 : (col fc55 4).Perm (levels 55) := by decide +kernel
theorem fc55_g4 : rowOK (gramRow fc55 4 48) 4 48 = true := by decide +kernel
theorem fc55_c5 : (col fc55 5).Perm (levels 55) := by decide +kernel
theorem fc55_g5 : rowOK (gramRow fc55 5 48) 5 48 = true := by decide +kernel
theorem fc55_c6 : (col fc55 6).Perm (levels 55) := by decide +kernel
theorem fc55_g6 : rowOK (gramRow fc55 6 48) 6 48 = true := by decide +kernel
theorem fc55_c7 : (col fc55 7).Perm (levels 55) := by decide +kernel
theorem fc55_g7 : rowOK (gramRow fc55 7 48) 7 48 = true := by decide +kernel
theorem fc55_c8 : (col fc55 8).Perm (levels 55) := by decide +kernel
theorem fc55_g8 : rowOK (gramRow fc55 8 48) 8 48 = true := by decide +kernel
theorem fc55_c9 : (col fc55 9).Perm (levels 55) := by decide +kernel
theorem fc55_g9 : rowOK (gramRow fc55 9 48) 9 48 = true := by decide +kernel

end OLH
