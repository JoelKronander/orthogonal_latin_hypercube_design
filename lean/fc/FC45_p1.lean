import FC45_d

/-! Columns 10–19 of the 45-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc45_c10 : (col fc45 10).Perm (levels 45) := by decide +kernel
theorem fc45_g10 : rowOK (gramRow fc45 10 36) 10 36 = true := by decide +kernel
theorem fc45_c11 : (col fc45 11).Perm (levels 45) := by decide +kernel
theorem fc45_g11 : rowOK (gramRow fc45 11 36) 11 36 = true := by decide +kernel
theorem fc45_c12 : (col fc45 12).Perm (levels 45) := by decide +kernel
theorem fc45_g12 : rowOK (gramRow fc45 12 36) 12 36 = true := by decide +kernel
theorem fc45_c13 : (col fc45 13).Perm (levels 45) := by decide +kernel
theorem fc45_g13 : rowOK (gramRow fc45 13 36) 13 36 = true := by decide +kernel
theorem fc45_c14 : (col fc45 14).Perm (levels 45) := by decide +kernel
theorem fc45_g14 : rowOK (gramRow fc45 14 36) 14 36 = true := by decide +kernel
theorem fc45_c15 : (col fc45 15).Perm (levels 45) := by decide +kernel
theorem fc45_g15 : rowOK (gramRow fc45 15 36) 15 36 = true := by decide +kernel
theorem fc45_c16 : (col fc45 16).Perm (levels 45) := by decide +kernel
theorem fc45_g16 : rowOK (gramRow fc45 16 36) 16 36 = true := by decide +kernel
theorem fc45_c17 : (col fc45 17).Perm (levels 45) := by decide +kernel
theorem fc45_g17 : rowOK (gramRow fc45 17 36) 17 36 = true := by decide +kernel
theorem fc45_c18 : (col fc45 18).Perm (levels 45) := by decide +kernel
theorem fc45_g18 : rowOK (gramRow fc45 18 36) 18 36 = true := by decide +kernel
theorem fc45_c19 : (col fc45 19).Perm (levels 45) := by decide +kernel
theorem fc45_g19 : rowOK (gramRow fc45 19 36) 19 36 = true := by decide +kernel

end OLH
