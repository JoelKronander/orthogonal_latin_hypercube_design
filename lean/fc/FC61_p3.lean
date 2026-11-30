import FC61_d

/-! Columns 30–39 of the 61-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc61_c30 : (col fc61 30).Perm (levels 61) := by decide +kernel
theorem fc61_g30 : rowOK (gramRow fc61 30 52) 30 52 = true := by decide +kernel
theorem fc61_c31 : (col fc61 31).Perm (levels 61) := by decide +kernel
theorem fc61_g31 : rowOK (gramRow fc61 31 52) 31 52 = true := by decide +kernel
theorem fc61_c32 : (col fc61 32).Perm (levels 61) := by decide +kernel
theorem fc61_g32 : rowOK (gramRow fc61 32 52) 32 52 = true := by decide +kernel
theorem fc61_c33 : (col fc61 33).Perm (levels 61) := by decide +kernel
theorem fc61_g33 : rowOK (gramRow fc61 33 52) 33 52 = true := by decide +kernel
theorem fc61_c34 : (col fc61 34).Perm (levels 61) := by decide +kernel
theorem fc61_g34 : rowOK (gramRow fc61 34 52) 34 52 = true := by decide +kernel
theorem fc61_c35 : (col fc61 35).Perm (levels 61) := by decide +kernel
theorem fc61_g35 : rowOK (gramRow fc61 35 52) 35 52 = true := by decide +kernel
theorem fc61_c36 : (col fc61 36).Perm (levels 61) := by decide +kernel
theorem fc61_g36 : rowOK (gramRow fc61 36 52) 36 52 = true := by decide +kernel
theorem fc61_c37 : (col fc61 37).Perm (levels 61) := by decide +kernel
theorem fc61_g37 : rowOK (gramRow fc61 37 52) 37 52 = true := by decide +kernel
theorem fc61_c38 : (col fc61 38).Perm (levels 61) := by decide +kernel
theorem fc61_g38 : rowOK (gramRow fc61 38 52) 38 52 = true := by decide +kernel
theorem fc61_c39 : (col fc61 39).Perm (levels 61) := by decide +kernel
theorem fc61_g39 : rowOK (gramRow fc61 39 52) 39 52 = true := by decide +kernel

end OLH
