import FC60_d

/-! Columns 50–51 of the 60-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc60_c50 : (col fc60 50).Perm (levels 60) := by decide +kernel
theorem fc60_g50 : rowOK (gramRow fc60 50 52) 50 52 = true := by decide +kernel
theorem fc60_c51 : (col fc60 51).Perm (levels 60) := by decide +kernel
theorem fc60_g51 : rowOK (gramRow fc60 51 52) 51 52 = true := by decide +kernel

end OLH
