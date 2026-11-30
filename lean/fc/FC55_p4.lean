import FC55_d

/-! Columns 40–47 of the 55-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc55_c40 : (col fc55 40).Perm (levels 55) := by decide +kernel
theorem fc55_g40 : rowOK (gramRow fc55 40 48) 40 48 = true := by decide +kernel
theorem fc55_c41 : (col fc55 41).Perm (levels 55) := by decide +kernel
theorem fc55_g41 : rowOK (gramRow fc55 41 48) 41 48 = true := by decide +kernel
theorem fc55_c42 : (col fc55 42).Perm (levels 55) := by decide +kernel
theorem fc55_g42 : rowOK (gramRow fc55 42 48) 42 48 = true := by decide +kernel
theorem fc55_c43 : (col fc55 43).Perm (levels 55) := by decide +kernel
theorem fc55_g43 : rowOK (gramRow fc55 43 48) 43 48 = true := by decide +kernel
theorem fc55_c44 : (col fc55 44).Perm (levels 55) := by decide +kernel
theorem fc55_g44 : rowOK (gramRow fc55 44 48) 44 48 = true := by decide +kernel
theorem fc55_c45 : (col fc55 45).Perm (levels 55) := by decide +kernel
theorem fc55_g45 : rowOK (gramRow fc55 45 48) 45 48 = true := by decide +kernel
theorem fc55_c46 : (col fc55 46).Perm (levels 55) := by decide +kernel
theorem fc55_g46 : rowOK (gramRow fc55 46 48) 46 48 = true := by decide +kernel
theorem fc55_c47 : (col fc55 47).Perm (levels 55) := by decide +kernel
theorem fc55_g47 : rowOK (gramRow fc55 47 48) 47 48 = true := by decide +kernel

end OLH
