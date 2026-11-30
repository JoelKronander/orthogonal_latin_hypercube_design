import FC41_d

/-! Columns 30–35 of the 41-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc41_c30 : (col fc41 30).Perm (levels 41) := by decide +kernel
theorem fc41_g30 : rowOK (gramRow fc41 30 36) 30 36 = true := by decide +kernel
theorem fc41_c31 : (col fc41 31).Perm (levels 41) := by decide +kernel
theorem fc41_g31 : rowOK (gramRow fc41 31 36) 31 36 = true := by decide +kernel
theorem fc41_c32 : (col fc41 32).Perm (levels 41) := by decide +kernel
theorem fc41_g32 : rowOK (gramRow fc41 32 36) 32 36 = true := by decide +kernel
theorem fc41_c33 : (col fc41 33).Perm (levels 41) := by decide +kernel
theorem fc41_g33 : rowOK (gramRow fc41 33 36) 33 36 = true := by decide +kernel
theorem fc41_c34 : (col fc41 34).Perm (levels 41) := by decide +kernel
theorem fc41_g34 : rowOK (gramRow fc41 34 36) 34 36 = true := by decide +kernel
theorem fc41_c35 : (col fc41 35).Perm (levels 41) := by decide +kernel
theorem fc41_g35 : rowOK (gramRow fc41 35 36) 35 36 = true := by decide +kernel

end OLH
