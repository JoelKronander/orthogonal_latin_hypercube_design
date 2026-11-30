import FC47_d

/-! Columns 30–39 of the 47-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc47_c30 : (col fc47 30).Perm (levels 47) := by decide +kernel
theorem fc47_g30 : rowOK (gramRow fc47 30 40) 30 40 = true := by decide +kernel
theorem fc47_c31 : (col fc47 31).Perm (levels 47) := by decide +kernel
theorem fc47_g31 : rowOK (gramRow fc47 31 40) 31 40 = true := by decide +kernel
theorem fc47_c32 : (col fc47 32).Perm (levels 47) := by decide +kernel
theorem fc47_g32 : rowOK (gramRow fc47 32 40) 32 40 = true := by decide +kernel
theorem fc47_c33 : (col fc47 33).Perm (levels 47) := by decide +kernel
theorem fc47_g33 : rowOK (gramRow fc47 33 40) 33 40 = true := by decide +kernel
theorem fc47_c34 : (col fc47 34).Perm (levels 47) := by decide +kernel
theorem fc47_g34 : rowOK (gramRow fc47 34 40) 34 40 = true := by decide +kernel
theorem fc47_c35 : (col fc47 35).Perm (levels 47) := by decide +kernel
theorem fc47_g35 : rowOK (gramRow fc47 35 40) 35 40 = true := by decide +kernel
theorem fc47_c36 : (col fc47 36).Perm (levels 47) := by decide +kernel
theorem fc47_g36 : rowOK (gramRow fc47 36 40) 36 40 = true := by decide +kernel
theorem fc47_c37 : (col fc47 37).Perm (levels 47) := by decide +kernel
theorem fc47_g37 : rowOK (gramRow fc47 37 40) 37 40 = true := by decide +kernel
theorem fc47_c38 : (col fc47 38).Perm (levels 47) := by decide +kernel
theorem fc47_g38 : rowOK (gramRow fc47 38 40) 38 40 = true := by decide +kernel
theorem fc47_c39 : (col fc47 39).Perm (levels 47) := by decide +kernel
theorem fc47_g39 : rowOK (gramRow fc47 39 40) 39 40 = true := by decide +kernel

end OLH
