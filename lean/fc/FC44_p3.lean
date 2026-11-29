import FC44_d

/-! Columns 30–35 of the 44-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc44_c30 : (col fc44 30).Perm (levels 44) := by decide +kernel
theorem fc44_g30 : rowOK (gramRow fc44 30 36) 30 36 = true := by decide +kernel
theorem fc44_c31 : (col fc44 31).Perm (levels 44) := by decide +kernel
theorem fc44_g31 : rowOK (gramRow fc44 31 36) 31 36 = true := by decide +kernel
theorem fc44_c32 : (col fc44 32).Perm (levels 44) := by decide +kernel
theorem fc44_g32 : rowOK (gramRow fc44 32 36) 32 36 = true := by decide +kernel
theorem fc44_c33 : (col fc44 33).Perm (levels 44) := by decide +kernel
theorem fc44_g33 : rowOK (gramRow fc44 33 36) 33 36 = true := by decide +kernel
theorem fc44_c34 : (col fc44 34).Perm (levels 44) := by decide +kernel
theorem fc44_g34 : rowOK (gramRow fc44 34 36) 34 36 = true := by decide +kernel
theorem fc44_c35 : (col fc44 35).Perm (levels 44) := by decide +kernel
theorem fc44_g35 : rowOK (gramRow fc44 35 36) 35 36 = true := by decide +kernel

end OLH
