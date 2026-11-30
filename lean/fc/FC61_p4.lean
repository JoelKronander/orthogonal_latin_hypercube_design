import FC61_d

/-! Columns 40–49 of the 61-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc61_c40 : (col fc61 40).Perm (levels 61) := by decide +kernel
theorem fc61_g40 : rowOK (gramRow fc61 40 52) 40 52 = true := by decide +kernel
theorem fc61_c41 : (col fc61 41).Perm (levels 61) := by decide +kernel
theorem fc61_g41 : rowOK (gramRow fc61 41 52) 41 52 = true := by decide +kernel
theorem fc61_c42 : (col fc61 42).Perm (levels 61) := by decide +kernel
theorem fc61_g42 : rowOK (gramRow fc61 42 52) 42 52 = true := by decide +kernel
theorem fc61_c43 : (col fc61 43).Perm (levels 61) := by decide +kernel
theorem fc61_g43 : rowOK (gramRow fc61 43 52) 43 52 = true := by decide +kernel
theorem fc61_c44 : (col fc61 44).Perm (levels 61) := by decide +kernel
theorem fc61_g44 : rowOK (gramRow fc61 44 52) 44 52 = true := by decide +kernel
theorem fc61_c45 : (col fc61 45).Perm (levels 61) := by decide +kernel
theorem fc61_g45 : rowOK (gramRow fc61 45 52) 45 52 = true := by decide +kernel
theorem fc61_c46 : (col fc61 46).Perm (levels 61) := by decide +kernel
theorem fc61_g46 : rowOK (gramRow fc61 46 52) 46 52 = true := by decide +kernel
theorem fc61_c47 : (col fc61 47).Perm (levels 61) := by decide +kernel
theorem fc61_g47 : rowOK (gramRow fc61 47 52) 47 52 = true := by decide +kernel
theorem fc61_c48 : (col fc61 48).Perm (levels 61) := by decide +kernel
theorem fc61_g48 : rowOK (gramRow fc61 48 52) 48 52 = true := by decide +kernel
theorem fc61_c49 : (col fc61 49).Perm (levels 61) := by decide +kernel
theorem fc61_g49 : rowOK (gramRow fc61 49 52) 49 52 = true := by decide +kernel

end OLH
