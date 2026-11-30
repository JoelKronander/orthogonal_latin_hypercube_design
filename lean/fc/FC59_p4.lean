import FC59_d

/-! Columns 40–47 of the 59-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc59_c40 : (col fc59 40).Perm (levels 59) := by decide +kernel
theorem fc59_g40 : rowOK (gramRow fc59 40 48) 40 48 = true := by decide +kernel
theorem fc59_c41 : (col fc59 41).Perm (levels 59) := by decide +kernel
theorem fc59_g41 : rowOK (gramRow fc59 41 48) 41 48 = true := by decide +kernel
theorem fc59_c42 : (col fc59 42).Perm (levels 59) := by decide +kernel
theorem fc59_g42 : rowOK (gramRow fc59 42 48) 42 48 = true := by decide +kernel
theorem fc59_c43 : (col fc59 43).Perm (levels 59) := by decide +kernel
theorem fc59_g43 : rowOK (gramRow fc59 43 48) 43 48 = true := by decide +kernel
theorem fc59_c44 : (col fc59 44).Perm (levels 59) := by decide +kernel
theorem fc59_g44 : rowOK (gramRow fc59 44 48) 44 48 = true := by decide +kernel
theorem fc59_c45 : (col fc59 45).Perm (levels 59) := by decide +kernel
theorem fc59_g45 : rowOK (gramRow fc59 45 48) 45 48 = true := by decide +kernel
theorem fc59_c46 : (col fc59 46).Perm (levels 59) := by decide +kernel
theorem fc59_g46 : rowOK (gramRow fc59 46 48) 46 48 = true := by decide +kernel
theorem fc59_c47 : (col fc59 47).Perm (levels 59) := by decide +kernel
theorem fc59_g47 : rowOK (gramRow fc59 47 48) 47 48 = true := by decide +kernel

end OLH
