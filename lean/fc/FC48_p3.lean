import FC48_d

/-! Columns 30–39 of the 48-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc48_c30 : (col fc48 30).Perm (levels 48) := by decide +kernel
theorem fc48_g30 : rowOK (gramRow fc48 30 40) 30 40 = true := by decide +kernel
theorem fc48_c31 : (col fc48 31).Perm (levels 48) := by decide +kernel
theorem fc48_g31 : rowOK (gramRow fc48 31 40) 31 40 = true := by decide +kernel
theorem fc48_c32 : (col fc48 32).Perm (levels 48) := by decide +kernel
theorem fc48_g32 : rowOK (gramRow fc48 32 40) 32 40 = true := by decide +kernel
theorem fc48_c33 : (col fc48 33).Perm (levels 48) := by decide +kernel
theorem fc48_g33 : rowOK (gramRow fc48 33 40) 33 40 = true := by decide +kernel
theorem fc48_c34 : (col fc48 34).Perm (levels 48) := by decide +kernel
theorem fc48_g34 : rowOK (gramRow fc48 34 40) 34 40 = true := by decide +kernel
theorem fc48_c35 : (col fc48 35).Perm (levels 48) := by decide +kernel
theorem fc48_g35 : rowOK (gramRow fc48 35 40) 35 40 = true := by decide +kernel
theorem fc48_c36 : (col fc48 36).Perm (levels 48) := by decide +kernel
theorem fc48_g36 : rowOK (gramRow fc48 36 40) 36 40 = true := by decide +kernel
theorem fc48_c37 : (col fc48 37).Perm (levels 48) := by decide +kernel
theorem fc48_g37 : rowOK (gramRow fc48 37 40) 37 40 = true := by decide +kernel
theorem fc48_c38 : (col fc48 38).Perm (levels 48) := by decide +kernel
theorem fc48_g38 : rowOK (gramRow fc48 38 40) 38 40 = true := by decide +kernel
theorem fc48_c39 : (col fc48 39).Perm (levels 48) := by decide +kernel
theorem fc48_g39 : rowOK (gramRow fc48 39 40) 39 40 = true := by decide +kernel

end OLH
