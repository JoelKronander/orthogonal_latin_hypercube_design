import FC57_d

/-! Columns 40–49 of the 57-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc57_c40 : (col fc57 40).Perm (levels 57) := by decide +kernel
theorem fc57_g40 : rowOK (gramRow fc57 40 52) 40 52 = true := by decide +kernel
theorem fc57_c41 : (col fc57 41).Perm (levels 57) := by decide +kernel
theorem fc57_g41 : rowOK (gramRow fc57 41 52) 41 52 = true := by decide +kernel
theorem fc57_c42 : (col fc57 42).Perm (levels 57) := by decide +kernel
theorem fc57_g42 : rowOK (gramRow fc57 42 52) 42 52 = true := by decide +kernel
theorem fc57_c43 : (col fc57 43).Perm (levels 57) := by decide +kernel
theorem fc57_g43 : rowOK (gramRow fc57 43 52) 43 52 = true := by decide +kernel
theorem fc57_c44 : (col fc57 44).Perm (levels 57) := by decide +kernel
theorem fc57_g44 : rowOK (gramRow fc57 44 52) 44 52 = true := by decide +kernel
theorem fc57_c45 : (col fc57 45).Perm (levels 57) := by decide +kernel
theorem fc57_g45 : rowOK (gramRow fc57 45 52) 45 52 = true := by decide +kernel
theorem fc57_c46 : (col fc57 46).Perm (levels 57) := by decide +kernel
theorem fc57_g46 : rowOK (gramRow fc57 46 52) 46 52 = true := by decide +kernel
theorem fc57_c47 : (col fc57 47).Perm (levels 57) := by decide +kernel
theorem fc57_g47 : rowOK (gramRow fc57 47 52) 47 52 = true := by decide +kernel
theorem fc57_c48 : (col fc57 48).Perm (levels 57) := by decide +kernel
theorem fc57_g48 : rowOK (gramRow fc57 48 52) 48 52 = true := by decide +kernel
theorem fc57_c49 : (col fc57 49).Perm (levels 57) := by decide +kernel
theorem fc57_g49 : rowOK (gramRow fc57 49 52) 49 52 = true := by decide +kernel

end OLH
