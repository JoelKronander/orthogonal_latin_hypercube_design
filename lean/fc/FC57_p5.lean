import FC57_d

/-! Columns 50–51 of the 57-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc57_c50 : (col fc57 50).Perm (levels 57) := by decide +kernel
theorem fc57_g50 : rowOK (gramRow fc57 50 52) 50 52 = true := by decide +kernel
theorem fc57_c51 : (col fc57 51).Perm (levels 57) := by decide +kernel
theorem fc57_g51 : rowOK (gramRow fc57 51 52) 51 52 = true := by decide +kernel

end OLH
