import FC52_d

/-! Columns 40–47 of the 52-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc52_c40 : (col fc52 40).Perm (levels 52) := by decide +kernel
theorem fc52_g40 : rowOK (gramRow fc52 40 48) 40 48 = true := by decide +kernel
theorem fc52_c41 : (col fc52 41).Perm (levels 52) := by decide +kernel
theorem fc52_g41 : rowOK (gramRow fc52 41 48) 41 48 = true := by decide +kernel
theorem fc52_c42 : (col fc52 42).Perm (levels 52) := by decide +kernel
theorem fc52_g42 : rowOK (gramRow fc52 42 48) 42 48 = true := by decide +kernel
theorem fc52_c43 : (col fc52 43).Perm (levels 52) := by decide +kernel
theorem fc52_g43 : rowOK (gramRow fc52 43 48) 43 48 = true := by decide +kernel
theorem fc52_c44 : (col fc52 44).Perm (levels 52) := by decide +kernel
theorem fc52_g44 : rowOK (gramRow fc52 44 48) 44 48 = true := by decide +kernel
theorem fc52_c45 : (col fc52 45).Perm (levels 52) := by decide +kernel
theorem fc52_g45 : rowOK (gramRow fc52 45 48) 45 48 = true := by decide +kernel
theorem fc52_c46 : (col fc52 46).Perm (levels 52) := by decide +kernel
theorem fc52_g46 : rowOK (gramRow fc52 46 48) 46 48 = true := by decide +kernel
theorem fc52_c47 : (col fc52 47).Perm (levels 52) := by decide +kernel
theorem fc52_g47 : rowOK (gramRow fc52 47 48) 47 48 = true := by decide +kernel

end OLH
