import FC17_d

/-! Columns 10–11 of the 17-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc17_c10 : (col fc17 10).Perm (levels 17) := by decide +kernel
theorem fc17_g10 : rowOK (gramRow fc17 10 12) 10 12 = true := by decide +kernel
theorem fc17_c11 : (col fc17 11).Perm (levels 17) := by decide +kernel
theorem fc17_g11 : rowOK (gramRow fc17 11 12) 11 12 = true := by decide +kernel

end OLH
