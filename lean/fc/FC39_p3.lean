import FC39_d

/-! Columns 30–31 of the 39-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc39_c30 : (col fc39 30).Perm (levels 39) := by decide +kernel
theorem fc39_g30 : rowOK (gramRow fc39 30 32) 30 32 = true := by decide +kernel
theorem fc39_c31 : (col fc39 31).Perm (levels 39) := by decide +kernel
theorem fc39_g31 : rowOK (gramRow fc39 31 32) 31 32 = true := by decide +kernel

end OLH
