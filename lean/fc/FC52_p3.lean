import FC52_d

/-! Columns 30–39 of the 52-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc52_c30 : (col fc52 30).Perm (levels 52) := by decide +kernel
theorem fc52_g30 : rowOK (gramRow fc52 30 48) 30 48 = true := by decide +kernel
theorem fc52_c31 : (col fc52 31).Perm (levels 52) := by decide +kernel
theorem fc52_g31 : rowOK (gramRow fc52 31 48) 31 48 = true := by decide +kernel
theorem fc52_c32 : (col fc52 32).Perm (levels 52) := by decide +kernel
theorem fc52_g32 : rowOK (gramRow fc52 32 48) 32 48 = true := by decide +kernel
theorem fc52_c33 : (col fc52 33).Perm (levels 52) := by decide +kernel
theorem fc52_g33 : rowOK (gramRow fc52 33 48) 33 48 = true := by decide +kernel
theorem fc52_c34 : (col fc52 34).Perm (levels 52) := by decide +kernel
theorem fc52_g34 : rowOK (gramRow fc52 34 48) 34 48 = true := by decide +kernel
theorem fc52_c35 : (col fc52 35).Perm (levels 52) := by decide +kernel
theorem fc52_g35 : rowOK (gramRow fc52 35 48) 35 48 = true := by decide +kernel
theorem fc52_c36 : (col fc52 36).Perm (levels 52) := by decide +kernel
theorem fc52_g36 : rowOK (gramRow fc52 36 48) 36 48 = true := by decide +kernel
theorem fc52_c37 : (col fc52 37).Perm (levels 52) := by decide +kernel
theorem fc52_g37 : rowOK (gramRow fc52 37 48) 37 48 = true := by decide +kernel
theorem fc52_c38 : (col fc52 38).Perm (levels 52) := by decide +kernel
theorem fc52_g38 : rowOK (gramRow fc52 38 48) 38 48 = true := by decide +kernel
theorem fc52_c39 : (col fc52 39).Perm (levels 52) := by decide +kernel
theorem fc52_g39 : rowOK (gramRow fc52 39 48) 39 48 = true := by decide +kernel

end OLH
