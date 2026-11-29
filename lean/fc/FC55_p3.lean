import FC55_d

/-! Columns 30–39 of the 55-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc55_c30 : (col fc55 30).Perm (levels 55) := by decide +kernel
theorem fc55_g30 : rowOK (gramRow fc55 30 48) 30 48 = true := by decide +kernel
theorem fc55_c31 : (col fc55 31).Perm (levels 55) := by decide +kernel
theorem fc55_g31 : rowOK (gramRow fc55 31 48) 31 48 = true := by decide +kernel
theorem fc55_c32 : (col fc55 32).Perm (levels 55) := by decide +kernel
theorem fc55_g32 : rowOK (gramRow fc55 32 48) 32 48 = true := by decide +kernel
theorem fc55_c33 : (col fc55 33).Perm (levels 55) := by decide +kernel
theorem fc55_g33 : rowOK (gramRow fc55 33 48) 33 48 = true := by decide +kernel
theorem fc55_c34 : (col fc55 34).Perm (levels 55) := by decide +kernel
theorem fc55_g34 : rowOK (gramRow fc55 34 48) 34 48 = true := by decide +kernel
theorem fc55_c35 : (col fc55 35).Perm (levels 55) := by decide +kernel
theorem fc55_g35 : rowOK (gramRow fc55 35 48) 35 48 = true := by decide +kernel
theorem fc55_c36 : (col fc55 36).Perm (levels 55) := by decide +kernel
theorem fc55_g36 : rowOK (gramRow fc55 36 48) 36 48 = true := by decide +kernel
theorem fc55_c37 : (col fc55 37).Perm (levels 55) := by decide +kernel
theorem fc55_g37 : rowOK (gramRow fc55 37 48) 37 48 = true := by decide +kernel
theorem fc55_c38 : (col fc55 38).Perm (levels 55) := by decide +kernel
theorem fc55_g38 : rowOK (gramRow fc55 38 48) 38 48 = true := by decide +kernel
theorem fc55_c39 : (col fc55 39).Perm (levels 55) := by decide +kernel
theorem fc55_g39 : rowOK (gramRow fc55 39 48) 39 48 = true := by decide +kernel

end OLH
