import FC56_d

/-! Columns 40–49 of the 56-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc56_c40 : (col fc56 40).Perm (levels 56) := by decide +kernel
theorem fc56_g40 : rowOK (gramRow fc56 40 52) 40 52 = true := by decide +kernel
theorem fc56_c41 : (col fc56 41).Perm (levels 56) := by decide +kernel
theorem fc56_g41 : rowOK (gramRow fc56 41 52) 41 52 = true := by decide +kernel
theorem fc56_c42 : (col fc56 42).Perm (levels 56) := by decide +kernel
theorem fc56_g42 : rowOK (gramRow fc56 42 52) 42 52 = true := by decide +kernel
theorem fc56_c43 : (col fc56 43).Perm (levels 56) := by decide +kernel
theorem fc56_g43 : rowOK (gramRow fc56 43 52) 43 52 = true := by decide +kernel
theorem fc56_c44 : (col fc56 44).Perm (levels 56) := by decide +kernel
theorem fc56_g44 : rowOK (gramRow fc56 44 52) 44 52 = true := by decide +kernel
theorem fc56_c45 : (col fc56 45).Perm (levels 56) := by decide +kernel
theorem fc56_g45 : rowOK (gramRow fc56 45 52) 45 52 = true := by decide +kernel
theorem fc56_c46 : (col fc56 46).Perm (levels 56) := by decide +kernel
theorem fc56_g46 : rowOK (gramRow fc56 46 52) 46 52 = true := by decide +kernel
theorem fc56_c47 : (col fc56 47).Perm (levels 56) := by decide +kernel
theorem fc56_g47 : rowOK (gramRow fc56 47 52) 47 52 = true := by decide +kernel
theorem fc56_c48 : (col fc56 48).Perm (levels 56) := by decide +kernel
theorem fc56_g48 : rowOK (gramRow fc56 48 52) 48 52 = true := by decide +kernel
theorem fc56_c49 : (col fc56 49).Perm (levels 56) := by decide +kernel
theorem fc56_g49 : rowOK (gramRow fc56 49 52) 49 52 = true := by decide +kernel

end OLH
