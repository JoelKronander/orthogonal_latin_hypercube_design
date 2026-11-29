import FC59_d

/-! Columns 30–39 of the 59-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc59_c30 : (col fc59 30).Perm (levels 59) := by decide +kernel
theorem fc59_g30 : rowOK (gramRow fc59 30 48) 30 48 = true := by decide +kernel
theorem fc59_c31 : (col fc59 31).Perm (levels 59) := by decide +kernel
theorem fc59_g31 : rowOK (gramRow fc59 31 48) 31 48 = true := by decide +kernel
theorem fc59_c32 : (col fc59 32).Perm (levels 59) := by decide +kernel
theorem fc59_g32 : rowOK (gramRow fc59 32 48) 32 48 = true := by decide +kernel
theorem fc59_c33 : (col fc59 33).Perm (levels 59) := by decide +kernel
theorem fc59_g33 : rowOK (gramRow fc59 33 48) 33 48 = true := by decide +kernel
theorem fc59_c34 : (col fc59 34).Perm (levels 59) := by decide +kernel
theorem fc59_g34 : rowOK (gramRow fc59 34 48) 34 48 = true := by decide +kernel
theorem fc59_c35 : (col fc59 35).Perm (levels 59) := by decide +kernel
theorem fc59_g35 : rowOK (gramRow fc59 35 48) 35 48 = true := by decide +kernel
theorem fc59_c36 : (col fc59 36).Perm (levels 59) := by decide +kernel
theorem fc59_g36 : rowOK (gramRow fc59 36 48) 36 48 = true := by decide +kernel
theorem fc59_c37 : (col fc59 37).Perm (levels 59) := by decide +kernel
theorem fc59_g37 : rowOK (gramRow fc59 37 48) 37 48 = true := by decide +kernel
theorem fc59_c38 : (col fc59 38).Perm (levels 59) := by decide +kernel
theorem fc59_g38 : rowOK (gramRow fc59 38 48) 38 48 = true := by decide +kernel
theorem fc59_c39 : (col fc59 39).Perm (levels 59) := by decide +kernel
theorem fc59_g39 : rowOK (gramRow fc59 39 48) 39 48 = true := by decide +kernel

end OLH
