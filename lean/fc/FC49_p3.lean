import FC49_d

/-! Columns 30–39 of the 49-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc49_c30 : (col fc49 30).Perm (levels 49) := by decide +kernel
theorem fc49_g30 : rowOK (gramRow fc49 30 40) 30 40 = true := by decide +kernel
theorem fc49_c31 : (col fc49 31).Perm (levels 49) := by decide +kernel
theorem fc49_g31 : rowOK (gramRow fc49 31 40) 31 40 = true := by decide +kernel
theorem fc49_c32 : (col fc49 32).Perm (levels 49) := by decide +kernel
theorem fc49_g32 : rowOK (gramRow fc49 32 40) 32 40 = true := by decide +kernel
theorem fc49_c33 : (col fc49 33).Perm (levels 49) := by decide +kernel
theorem fc49_g33 : rowOK (gramRow fc49 33 40) 33 40 = true := by decide +kernel
theorem fc49_c34 : (col fc49 34).Perm (levels 49) := by decide +kernel
theorem fc49_g34 : rowOK (gramRow fc49 34 40) 34 40 = true := by decide +kernel
theorem fc49_c35 : (col fc49 35).Perm (levels 49) := by decide +kernel
theorem fc49_g35 : rowOK (gramRow fc49 35 40) 35 40 = true := by decide +kernel
theorem fc49_c36 : (col fc49 36).Perm (levels 49) := by decide +kernel
theorem fc49_g36 : rowOK (gramRow fc49 36 40) 36 40 = true := by decide +kernel
theorem fc49_c37 : (col fc49 37).Perm (levels 49) := by decide +kernel
theorem fc49_g37 : rowOK (gramRow fc49 37 40) 37 40 = true := by decide +kernel
theorem fc49_c38 : (col fc49 38).Perm (levels 49) := by decide +kernel
theorem fc49_g38 : rowOK (gramRow fc49 38 40) 38 40 = true := by decide +kernel
theorem fc49_c39 : (col fc49 39).Perm (levels 49) := by decide +kernel
theorem fc49_g39 : rowOK (gramRow fc49 39 40) 39 40 = true := by decide +kernel

end OLH
