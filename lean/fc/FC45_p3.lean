import FC45_d

/-! Columns 30–35 of the 45-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc45_c30 : (col fc45 30).Perm (levels 45) := by decide +kernel
theorem fc45_g30 : rowOK (gramRow fc45 30 36) 30 36 = true := by decide +kernel
theorem fc45_c31 : (col fc45 31).Perm (levels 45) := by decide +kernel
theorem fc45_g31 : rowOK (gramRow fc45 31 36) 31 36 = true := by decide +kernel
theorem fc45_c32 : (col fc45 32).Perm (levels 45) := by decide +kernel
theorem fc45_g32 : rowOK (gramRow fc45 32 36) 32 36 = true := by decide +kernel
theorem fc45_c33 : (col fc45 33).Perm (levels 45) := by decide +kernel
theorem fc45_g33 : rowOK (gramRow fc45 33 36) 33 36 = true := by decide +kernel
theorem fc45_c34 : (col fc45 34).Perm (levels 45) := by decide +kernel
theorem fc45_g34 : rowOK (gramRow fc45 34 36) 34 36 = true := by decide +kernel
theorem fc45_c35 : (col fc45 35).Perm (levels 45) := by decide +kernel
theorem fc45_g35 : rowOK (gramRow fc45 35 36) 35 36 = true := by decide +kernel

end OLH
