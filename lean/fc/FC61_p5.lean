import FC61_d

/-! Columns 50–51 of the 61-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc61_c50 : (col fc61 50).Perm (levels 61) := by decide +kernel
theorem fc61_g50 : rowOK (gramRow fc61 50 52) 50 52 = true := by decide +kernel
theorem fc61_c51 : (col fc61 51).Perm (levels 61) := by decide +kernel
theorem fc61_g51 : rowOK (gramRow fc61 51 52) 51 52 = true := by decide +kernel

end OLH
