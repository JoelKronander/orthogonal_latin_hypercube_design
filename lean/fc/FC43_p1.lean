import FC43_d

/-! Columns 10–19 of the 43-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc43_c10 : (col fc43 10).Perm (levels 43) := by decide +kernel
theorem fc43_g10 : rowOK (gramRow fc43 10 36) 10 36 = true := by decide +kernel
theorem fc43_c11 : (col fc43 11).Perm (levels 43) := by decide +kernel
theorem fc43_g11 : rowOK (gramRow fc43 11 36) 11 36 = true := by decide +kernel
theorem fc43_c12 : (col fc43 12).Perm (levels 43) := by decide +kernel
theorem fc43_g12 : rowOK (gramRow fc43 12 36) 12 36 = true := by decide +kernel
theorem fc43_c13 : (col fc43 13).Perm (levels 43) := by decide +kernel
theorem fc43_g13 : rowOK (gramRow fc43 13 36) 13 36 = true := by decide +kernel
theorem fc43_c14 : (col fc43 14).Perm (levels 43) := by decide +kernel
theorem fc43_g14 : rowOK (gramRow fc43 14 36) 14 36 = true := by decide +kernel
theorem fc43_c15 : (col fc43 15).Perm (levels 43) := by decide +kernel
theorem fc43_g15 : rowOK (gramRow fc43 15 36) 15 36 = true := by decide +kernel
theorem fc43_c16 : (col fc43 16).Perm (levels 43) := by decide +kernel
theorem fc43_g16 : rowOK (gramRow fc43 16 36) 16 36 = true := by decide +kernel
theorem fc43_c17 : (col fc43 17).Perm (levels 43) := by decide +kernel
theorem fc43_g17 : rowOK (gramRow fc43 17 36) 17 36 = true := by decide +kernel
theorem fc43_c18 : (col fc43 18).Perm (levels 43) := by decide +kernel
theorem fc43_g18 : rowOK (gramRow fc43 18 36) 18 36 = true := by decide +kernel
theorem fc43_c19 : (col fc43 19).Perm (levels 43) := by decide +kernel
theorem fc43_g19 : rowOK (gramRow fc43 19 36) 19 36 = true := by decide +kernel

end OLH
