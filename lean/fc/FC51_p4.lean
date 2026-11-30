import FC51_d

/-! Columns 40–43 of the 51-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc51_c40 : (col fc51 40).Perm (levels 51) := by decide +kernel
theorem fc51_g40 : rowOK (gramRow fc51 40 44) 40 44 = true := by decide +kernel
theorem fc51_c41 : (col fc51 41).Perm (levels 51) := by decide +kernel
theorem fc51_g41 : rowOK (gramRow fc51 41 44) 41 44 = true := by decide +kernel
theorem fc51_c42 : (col fc51 42).Perm (levels 51) := by decide +kernel
theorem fc51_g42 : rowOK (gramRow fc51 42 44) 42 44 = true := by decide +kernel
theorem fc51_c43 : (col fc51 43).Perm (levels 51) := by decide +kernel
theorem fc51_g43 : rowOK (gramRow fc51 43 44) 43 44 = true := by decide +kernel

end OLH
