import FC49_d

/-! Columns 10–19 of the 49-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc49_c10 : (col fc49 10).Perm (levels 49) := by decide +kernel
theorem fc49_g10 : rowOK (gramRow fc49 10 40) 10 40 = true := by decide +kernel
theorem fc49_c11 : (col fc49 11).Perm (levels 49) := by decide +kernel
theorem fc49_g11 : rowOK (gramRow fc49 11 40) 11 40 = true := by decide +kernel
theorem fc49_c12 : (col fc49 12).Perm (levels 49) := by decide +kernel
theorem fc49_g12 : rowOK (gramRow fc49 12 40) 12 40 = true := by decide +kernel
theorem fc49_c13 : (col fc49 13).Perm (levels 49) := by decide +kernel
theorem fc49_g13 : rowOK (gramRow fc49 13 40) 13 40 = true := by decide +kernel
theorem fc49_c14 : (col fc49 14).Perm (levels 49) := by decide +kernel
theorem fc49_g14 : rowOK (gramRow fc49 14 40) 14 40 = true := by decide +kernel
theorem fc49_c15 : (col fc49 15).Perm (levels 49) := by decide +kernel
theorem fc49_g15 : rowOK (gramRow fc49 15 40) 15 40 = true := by decide +kernel
theorem fc49_c16 : (col fc49 16).Perm (levels 49) := by decide +kernel
theorem fc49_g16 : rowOK (gramRow fc49 16 40) 16 40 = true := by decide +kernel
theorem fc49_c17 : (col fc49 17).Perm (levels 49) := by decide +kernel
theorem fc49_g17 : rowOK (gramRow fc49 17 40) 17 40 = true := by decide +kernel
theorem fc49_c18 : (col fc49 18).Perm (levels 49) := by decide +kernel
theorem fc49_g18 : rowOK (gramRow fc49 18 40) 18 40 = true := by decide +kernel
theorem fc49_c19 : (col fc49 19).Perm (levels 49) := by decide +kernel
theorem fc49_g19 : rowOK (gramRow fc49 19 40) 19 40 = true := by decide +kernel

end OLH
