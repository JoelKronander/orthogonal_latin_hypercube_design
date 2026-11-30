import FC40_d

/-! Columns 10–19 of the 40-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc40_c10 : (col fc40 10).Perm (levels 40) := by decide +kernel
theorem fc40_g10 : rowOK (gramRow fc40 10 36) 10 36 = true := by decide +kernel
theorem fc40_c11 : (col fc40 11).Perm (levels 40) := by decide +kernel
theorem fc40_g11 : rowOK (gramRow fc40 11 36) 11 36 = true := by decide +kernel
theorem fc40_c12 : (col fc40 12).Perm (levels 40) := by decide +kernel
theorem fc40_g12 : rowOK (gramRow fc40 12 36) 12 36 = true := by decide +kernel
theorem fc40_c13 : (col fc40 13).Perm (levels 40) := by decide +kernel
theorem fc40_g13 : rowOK (gramRow fc40 13 36) 13 36 = true := by decide +kernel
theorem fc40_c14 : (col fc40 14).Perm (levels 40) := by decide +kernel
theorem fc40_g14 : rowOK (gramRow fc40 14 36) 14 36 = true := by decide +kernel
theorem fc40_c15 : (col fc40 15).Perm (levels 40) := by decide +kernel
theorem fc40_g15 : rowOK (gramRow fc40 15 36) 15 36 = true := by decide +kernel
theorem fc40_c16 : (col fc40 16).Perm (levels 40) := by decide +kernel
theorem fc40_g16 : rowOK (gramRow fc40 16 36) 16 36 = true := by decide +kernel
theorem fc40_c17 : (col fc40 17).Perm (levels 40) := by decide +kernel
theorem fc40_g17 : rowOK (gramRow fc40 17 36) 17 36 = true := by decide +kernel
theorem fc40_c18 : (col fc40 18).Perm (levels 40) := by decide +kernel
theorem fc40_g18 : rowOK (gramRow fc40 18 36) 18 36 = true := by decide +kernel
theorem fc40_c19 : (col fc40 19).Perm (levels 40) := by decide +kernel
theorem fc40_g19 : rowOK (gramRow fc40 19 36) 19 36 = true := by decide +kernel

end OLH
