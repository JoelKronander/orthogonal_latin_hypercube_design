import FC53_d

/-! Columns 30–39 of the 53-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc53_c30 : (col fc53 30).Perm (levels 53) := by decide +kernel
theorem fc53_g30 : rowOK (gramRow fc53 30 44) 30 44 = true := by decide +kernel
theorem fc53_c31 : (col fc53 31).Perm (levels 53) := by decide +kernel
theorem fc53_g31 : rowOK (gramRow fc53 31 44) 31 44 = true := by decide +kernel
theorem fc53_c32 : (col fc53 32).Perm (levels 53) := by decide +kernel
theorem fc53_g32 : rowOK (gramRow fc53 32 44) 32 44 = true := by decide +kernel
theorem fc53_c33 : (col fc53 33).Perm (levels 53) := by decide +kernel
theorem fc53_g33 : rowOK (gramRow fc53 33 44) 33 44 = true := by decide +kernel
theorem fc53_c34 : (col fc53 34).Perm (levels 53) := by decide +kernel
theorem fc53_g34 : rowOK (gramRow fc53 34 44) 34 44 = true := by decide +kernel
theorem fc53_c35 : (col fc53 35).Perm (levels 53) := by decide +kernel
theorem fc53_g35 : rowOK (gramRow fc53 35 44) 35 44 = true := by decide +kernel
theorem fc53_c36 : (col fc53 36).Perm (levels 53) := by decide +kernel
theorem fc53_g36 : rowOK (gramRow fc53 36 44) 36 44 = true := by decide +kernel
theorem fc53_c37 : (col fc53 37).Perm (levels 53) := by decide +kernel
theorem fc53_g37 : rowOK (gramRow fc53 37 44) 37 44 = true := by decide +kernel
theorem fc53_c38 : (col fc53 38).Perm (levels 53) := by decide +kernel
theorem fc53_g38 : rowOK (gramRow fc53 38 44) 38 44 = true := by decide +kernel
theorem fc53_c39 : (col fc53 39).Perm (levels 53) := by decide +kernel
theorem fc53_g39 : rowOK (gramRow fc53 39 44) 39 44 = true := by decide +kernel

end OLH
