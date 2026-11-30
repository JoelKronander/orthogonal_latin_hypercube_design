import FC57_d

/-! Columns 30–39 of the 57-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc57_c30 : (col fc57 30).Perm (levels 57) := by decide +kernel
theorem fc57_g30 : rowOK (gramRow fc57 30 52) 30 52 = true := by decide +kernel
theorem fc57_c31 : (col fc57 31).Perm (levels 57) := by decide +kernel
theorem fc57_g31 : rowOK (gramRow fc57 31 52) 31 52 = true := by decide +kernel
theorem fc57_c32 : (col fc57 32).Perm (levels 57) := by decide +kernel
theorem fc57_g32 : rowOK (gramRow fc57 32 52) 32 52 = true := by decide +kernel
theorem fc57_c33 : (col fc57 33).Perm (levels 57) := by decide +kernel
theorem fc57_g33 : rowOK (gramRow fc57 33 52) 33 52 = true := by decide +kernel
theorem fc57_c34 : (col fc57 34).Perm (levels 57) := by decide +kernel
theorem fc57_g34 : rowOK (gramRow fc57 34 52) 34 52 = true := by decide +kernel
theorem fc57_c35 : (col fc57 35).Perm (levels 57) := by decide +kernel
theorem fc57_g35 : rowOK (gramRow fc57 35 52) 35 52 = true := by decide +kernel
theorem fc57_c36 : (col fc57 36).Perm (levels 57) := by decide +kernel
theorem fc57_g36 : rowOK (gramRow fc57 36 52) 36 52 = true := by decide +kernel
theorem fc57_c37 : (col fc57 37).Perm (levels 57) := by decide +kernel
theorem fc57_g37 : rowOK (gramRow fc57 37 52) 37 52 = true := by decide +kernel
theorem fc57_c38 : (col fc57 38).Perm (levels 57) := by decide +kernel
theorem fc57_g38 : rowOK (gramRow fc57 38 52) 38 52 = true := by decide +kernel
theorem fc57_c39 : (col fc57 39).Perm (levels 57) := by decide +kernel
theorem fc57_g39 : rowOK (gramRow fc57 39 52) 39 52 = true := by decide +kernel

end OLH
