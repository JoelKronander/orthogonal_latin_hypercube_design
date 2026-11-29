import FC56_d

/-! Columns 30–39 of the 56-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc56_c30 : (col fc56 30).Perm (levels 56) := by decide +kernel
theorem fc56_g30 : rowOK (gramRow fc56 30 52) 30 52 = true := by decide +kernel
theorem fc56_c31 : (col fc56 31).Perm (levels 56) := by decide +kernel
theorem fc56_g31 : rowOK (gramRow fc56 31 52) 31 52 = true := by decide +kernel
theorem fc56_c32 : (col fc56 32).Perm (levels 56) := by decide +kernel
theorem fc56_g32 : rowOK (gramRow fc56 32 52) 32 52 = true := by decide +kernel
theorem fc56_c33 : (col fc56 33).Perm (levels 56) := by decide +kernel
theorem fc56_g33 : rowOK (gramRow fc56 33 52) 33 52 = true := by decide +kernel
theorem fc56_c34 : (col fc56 34).Perm (levels 56) := by decide +kernel
theorem fc56_g34 : rowOK (gramRow fc56 34 52) 34 52 = true := by decide +kernel
theorem fc56_c35 : (col fc56 35).Perm (levels 56) := by decide +kernel
theorem fc56_g35 : rowOK (gramRow fc56 35 52) 35 52 = true := by decide +kernel
theorem fc56_c36 : (col fc56 36).Perm (levels 56) := by decide +kernel
theorem fc56_g36 : rowOK (gramRow fc56 36 52) 36 52 = true := by decide +kernel
theorem fc56_c37 : (col fc56 37).Perm (levels 56) := by decide +kernel
theorem fc56_g37 : rowOK (gramRow fc56 37 52) 37 52 = true := by decide +kernel
theorem fc56_c38 : (col fc56 38).Perm (levels 56) := by decide +kernel
theorem fc56_g38 : rowOK (gramRow fc56 38 52) 38 52 = true := by decide +kernel
theorem fc56_c39 : (col fc56 39).Perm (levels 56) := by decide +kernel
theorem fc56_g39 : rowOK (gramRow fc56 39 52) 39 52 = true := by decide +kernel

end OLH
