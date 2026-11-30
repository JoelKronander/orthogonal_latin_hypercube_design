import FC43_d

/-! Columns 30–35 of the 43-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc43_c30 : (col fc43 30).Perm (levels 43) := by decide +kernel
theorem fc43_g30 : rowOK (gramRow fc43 30 36) 30 36 = true := by decide +kernel
theorem fc43_c31 : (col fc43 31).Perm (levels 43) := by decide +kernel
theorem fc43_g31 : rowOK (gramRow fc43 31 36) 31 36 = true := by decide +kernel
theorem fc43_c32 : (col fc43 32).Perm (levels 43) := by decide +kernel
theorem fc43_g32 : rowOK (gramRow fc43 32 36) 32 36 = true := by decide +kernel
theorem fc43_c33 : (col fc43 33).Perm (levels 43) := by decide +kernel
theorem fc43_g33 : rowOK (gramRow fc43 33 36) 33 36 = true := by decide +kernel
theorem fc43_c34 : (col fc43 34).Perm (levels 43) := by decide +kernel
theorem fc43_g34 : rowOK (gramRow fc43 34 36) 34 36 = true := by decide +kernel
theorem fc43_c35 : (col fc43 35).Perm (levels 43) := by decide +kernel
theorem fc43_g35 : rowOK (gramRow fc43 35 36) 35 36 = true := by decide +kernel

end OLH
