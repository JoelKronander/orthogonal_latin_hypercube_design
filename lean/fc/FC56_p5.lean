import FC56_d

/-! Columns 50–51 of the 56-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc56_c50 : (col fc56 50).Perm (levels 56) := by decide +kernel
theorem fc56_g50 : rowOK (gramRow fc56 50 52) 50 52 = true := by decide +kernel
theorem fc56_c51 : (col fc56 51).Perm (levels 56) := by decide +kernel
theorem fc56_g51 : rowOK (gramRow fc56 51 52) 51 52 = true := by decide +kernel

end OLH
