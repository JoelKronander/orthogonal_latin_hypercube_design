import FC51_d

/-! Columns 30–39 of the 51-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc51_c30 : (col fc51 30).Perm (levels 51) := by decide +kernel
theorem fc51_g30 : rowOK (gramRow fc51 30 44) 30 44 = true := by decide +kernel
theorem fc51_c31 : (col fc51 31).Perm (levels 51) := by decide +kernel
theorem fc51_g31 : rowOK (gramRow fc51 31 44) 31 44 = true := by decide +kernel
theorem fc51_c32 : (col fc51 32).Perm (levels 51) := by decide +kernel
theorem fc51_g32 : rowOK (gramRow fc51 32 44) 32 44 = true := by decide +kernel
theorem fc51_c33 : (col fc51 33).Perm (levels 51) := by decide +kernel
theorem fc51_g33 : rowOK (gramRow fc51 33 44) 33 44 = true := by decide +kernel
theorem fc51_c34 : (col fc51 34).Perm (levels 51) := by decide +kernel
theorem fc51_g34 : rowOK (gramRow fc51 34 44) 34 44 = true := by decide +kernel
theorem fc51_c35 : (col fc51 35).Perm (levels 51) := by decide +kernel
theorem fc51_g35 : rowOK (gramRow fc51 35 44) 35 44 = true := by decide +kernel
theorem fc51_c36 : (col fc51 36).Perm (levels 51) := by decide +kernel
theorem fc51_g36 : rowOK (gramRow fc51 36 44) 36 44 = true := by decide +kernel
theorem fc51_c37 : (col fc51 37).Perm (levels 51) := by decide +kernel
theorem fc51_g37 : rowOK (gramRow fc51 37 44) 37 44 = true := by decide +kernel
theorem fc51_c38 : (col fc51 38).Perm (levels 51) := by decide +kernel
theorem fc51_g38 : rowOK (gramRow fc51 38 44) 38 44 = true := by decide +kernel
theorem fc51_c39 : (col fc51 39).Perm (levels 51) := by decide +kernel
theorem fc51_g39 : rowOK (gramRow fc51 39 44) 39 44 = true := by decide +kernel

end OLH
