import FC60_d

/-! Columns 30–39 of the 60-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc60_c30 : (col fc60 30).Perm (levels 60) := by decide +kernel
theorem fc60_g30 : rowOK (gramRow fc60 30 52) 30 52 = true := by decide +kernel
theorem fc60_c31 : (col fc60 31).Perm (levels 60) := by decide +kernel
theorem fc60_g31 : rowOK (gramRow fc60 31 52) 31 52 = true := by decide +kernel
theorem fc60_c32 : (col fc60 32).Perm (levels 60) := by decide +kernel
theorem fc60_g32 : rowOK (gramRow fc60 32 52) 32 52 = true := by decide +kernel
theorem fc60_c33 : (col fc60 33).Perm (levels 60) := by decide +kernel
theorem fc60_g33 : rowOK (gramRow fc60 33 52) 33 52 = true := by decide +kernel
theorem fc60_c34 : (col fc60 34).Perm (levels 60) := by decide +kernel
theorem fc60_g34 : rowOK (gramRow fc60 34 52) 34 52 = true := by decide +kernel
theorem fc60_c35 : (col fc60 35).Perm (levels 60) := by decide +kernel
theorem fc60_g35 : rowOK (gramRow fc60 35 52) 35 52 = true := by decide +kernel
theorem fc60_c36 : (col fc60 36).Perm (levels 60) := by decide +kernel
theorem fc60_g36 : rowOK (gramRow fc60 36 52) 36 52 = true := by decide +kernel
theorem fc60_c37 : (col fc60 37).Perm (levels 60) := by decide +kernel
theorem fc60_g37 : rowOK (gramRow fc60 37 52) 37 52 = true := by decide +kernel
theorem fc60_c38 : (col fc60 38).Perm (levels 60) := by decide +kernel
theorem fc60_g38 : rowOK (gramRow fc60 38 52) 38 52 = true := by decide +kernel
theorem fc60_c39 : (col fc60 39).Perm (levels 60) := by decide +kernel
theorem fc60_g39 : rowOK (gramRow fc60 39 52) 39 52 = true := by decide +kernel

end OLH
