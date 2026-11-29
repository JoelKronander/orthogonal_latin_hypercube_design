import FC53_d

/-! Columns 10–19 of the 53-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc53_c10 : (col fc53 10).Perm (levels 53) := by decide +kernel
theorem fc53_g10 : rowOK (gramRow fc53 10 44) 10 44 = true := by decide +kernel
theorem fc53_c11 : (col fc53 11).Perm (levels 53) := by decide +kernel
theorem fc53_g11 : rowOK (gramRow fc53 11 44) 11 44 = true := by decide +kernel
theorem fc53_c12 : (col fc53 12).Perm (levels 53) := by decide +kernel
theorem fc53_g12 : rowOK (gramRow fc53 12 44) 12 44 = true := by decide +kernel
theorem fc53_c13 : (col fc53 13).Perm (levels 53) := by decide +kernel
theorem fc53_g13 : rowOK (gramRow fc53 13 44) 13 44 = true := by decide +kernel
theorem fc53_c14 : (col fc53 14).Perm (levels 53) := by decide +kernel
theorem fc53_g14 : rowOK (gramRow fc53 14 44) 14 44 = true := by decide +kernel
theorem fc53_c15 : (col fc53 15).Perm (levels 53) := by decide +kernel
theorem fc53_g15 : rowOK (gramRow fc53 15 44) 15 44 = true := by decide +kernel
theorem fc53_c16 : (col fc53 16).Perm (levels 53) := by decide +kernel
theorem fc53_g16 : rowOK (gramRow fc53 16 44) 16 44 = true := by decide +kernel
theorem fc53_c17 : (col fc53 17).Perm (levels 53) := by decide +kernel
theorem fc53_g17 : rowOK (gramRow fc53 17 44) 17 44 = true := by decide +kernel
theorem fc53_c18 : (col fc53 18).Perm (levels 53) := by decide +kernel
theorem fc53_g18 : rowOK (gramRow fc53 18 44) 18 44 = true := by decide +kernel
theorem fc53_c19 : (col fc53 19).Perm (levels 53) := by decide +kernel
theorem fc53_g19 : rowOK (gramRow fc53 19 44) 19 44 = true := by decide +kernel

end OLH
