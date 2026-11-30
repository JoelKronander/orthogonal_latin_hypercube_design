import FC44_d

/-! Columns 10–19 of the 44-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc44_c10 : (col fc44 10).Perm (levels 44) := by decide +kernel
theorem fc44_g10 : rowOK (gramRow fc44 10 36) 10 36 = true := by decide +kernel
theorem fc44_c11 : (col fc44 11).Perm (levels 44) := by decide +kernel
theorem fc44_g11 : rowOK (gramRow fc44 11 36) 11 36 = true := by decide +kernel
theorem fc44_c12 : (col fc44 12).Perm (levels 44) := by decide +kernel
theorem fc44_g12 : rowOK (gramRow fc44 12 36) 12 36 = true := by decide +kernel
theorem fc44_c13 : (col fc44 13).Perm (levels 44) := by decide +kernel
theorem fc44_g13 : rowOK (gramRow fc44 13 36) 13 36 = true := by decide +kernel
theorem fc44_c14 : (col fc44 14).Perm (levels 44) := by decide +kernel
theorem fc44_g14 : rowOK (gramRow fc44 14 36) 14 36 = true := by decide +kernel
theorem fc44_c15 : (col fc44 15).Perm (levels 44) := by decide +kernel
theorem fc44_g15 : rowOK (gramRow fc44 15 36) 15 36 = true := by decide +kernel
theorem fc44_c16 : (col fc44 16).Perm (levels 44) := by decide +kernel
theorem fc44_g16 : rowOK (gramRow fc44 16 36) 16 36 = true := by decide +kernel
theorem fc44_c17 : (col fc44 17).Perm (levels 44) := by decide +kernel
theorem fc44_g17 : rowOK (gramRow fc44 17 36) 17 36 = true := by decide +kernel
theorem fc44_c18 : (col fc44 18).Perm (levels 44) := by decide +kernel
theorem fc44_g18 : rowOK (gramRow fc44 18 36) 18 36 = true := by decide +kernel
theorem fc44_c19 : (col fc44 19).Perm (levels 44) := by decide +kernel
theorem fc44_g19 : rowOK (gramRow fc44 19 36) 19 36 = true := by decide +kernel

end OLH
