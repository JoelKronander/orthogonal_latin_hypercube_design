import FC53_d

/-! Columns 40–43 of the 53-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc53_c40 : (col fc53 40).Perm (levels 53) := by decide +kernel
theorem fc53_g40 : rowOK (gramRow fc53 40 44) 40 44 = true := by decide +kernel
theorem fc53_c41 : (col fc53 41).Perm (levels 53) := by decide +kernel
theorem fc53_g41 : rowOK (gramRow fc53 41 44) 41 44 = true := by decide +kernel
theorem fc53_c42 : (col fc53 42).Perm (levels 53) := by decide +kernel
theorem fc53_g42 : rowOK (gramRow fc53 42 44) 42 44 = true := by decide +kernel
theorem fc53_c43 : (col fc53 43).Perm (levels 53) := by decide +kernel
theorem fc53_g43 : rowOK (gramRow fc53 43 44) 43 44 = true := by decide +kernel

end OLH
