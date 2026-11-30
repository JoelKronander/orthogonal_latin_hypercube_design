import FC40_d

/-! Columns 30–35 of the 40-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc40_c30 : (col fc40 30).Perm (levels 40) := by decide +kernel
theorem fc40_g30 : rowOK (gramRow fc40 30 36) 30 36 = true := by decide +kernel
theorem fc40_c31 : (col fc40 31).Perm (levels 40) := by decide +kernel
theorem fc40_g31 : rowOK (gramRow fc40 31 36) 31 36 = true := by decide +kernel
theorem fc40_c32 : (col fc40 32).Perm (levels 40) := by decide +kernel
theorem fc40_g32 : rowOK (gramRow fc40 32 36) 32 36 = true := by decide +kernel
theorem fc40_c33 : (col fc40 33).Perm (levels 40) := by decide +kernel
theorem fc40_g33 : rowOK (gramRow fc40 33 36) 33 36 = true := by decide +kernel
theorem fc40_c34 : (col fc40 34).Perm (levels 40) := by decide +kernel
theorem fc40_g34 : rowOK (gramRow fc40 34 36) 34 36 = true := by decide +kernel
theorem fc40_c35 : (col fc40 35).Perm (levels 40) := by decide +kernel
theorem fc40_g35 : rowOK (gramRow fc40 35 36) 35 36 = true := by decide +kernel

end OLH
