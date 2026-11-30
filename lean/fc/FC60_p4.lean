import FC60_d

/-! Columns 40–49 of the 60-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc60_c40 : (col fc60 40).Perm (levels 60) := by decide +kernel
theorem fc60_g40 : rowOK (gramRow fc60 40 52) 40 52 = true := by decide +kernel
theorem fc60_c41 : (col fc60 41).Perm (levels 60) := by decide +kernel
theorem fc60_g41 : rowOK (gramRow fc60 41 52) 41 52 = true := by decide +kernel
theorem fc60_c42 : (col fc60 42).Perm (levels 60) := by decide +kernel
theorem fc60_g42 : rowOK (gramRow fc60 42 52) 42 52 = true := by decide +kernel
theorem fc60_c43 : (col fc60 43).Perm (levels 60) := by decide +kernel
theorem fc60_g43 : rowOK (gramRow fc60 43 52) 43 52 = true := by decide +kernel
theorem fc60_c44 : (col fc60 44).Perm (levels 60) := by decide +kernel
theorem fc60_g44 : rowOK (gramRow fc60 44 52) 44 52 = true := by decide +kernel
theorem fc60_c45 : (col fc60 45).Perm (levels 60) := by decide +kernel
theorem fc60_g45 : rowOK (gramRow fc60 45 52) 45 52 = true := by decide +kernel
theorem fc60_c46 : (col fc60 46).Perm (levels 60) := by decide +kernel
theorem fc60_g46 : rowOK (gramRow fc60 46 52) 46 52 = true := by decide +kernel
theorem fc60_c47 : (col fc60 47).Perm (levels 60) := by decide +kernel
theorem fc60_g47 : rowOK (gramRow fc60 47 52) 47 52 = true := by decide +kernel
theorem fc60_c48 : (col fc60 48).Perm (levels 60) := by decide +kernel
theorem fc60_g48 : rowOK (gramRow fc60 48 52) 48 52 = true := by decide +kernel
theorem fc60_c49 : (col fc60 49).Perm (levels 60) := by decide +kernel
theorem fc60_g49 : rowOK (gramRow fc60 49 52) 49 52 = true := by decide +kernel

end OLH
