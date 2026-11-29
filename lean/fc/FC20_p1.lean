import FC20_d

/-! Columns 10–11 of the 20-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc20_c10 : (col fc20 10).Perm (levels 20) := by decide +kernel
theorem fc20_g10 : rowOK (gramRow fc20 10 12) 10 12 = true := by decide +kernel
theorem fc20_c11 : (col fc20 11).Perm (levels 20) := by decide +kernel
theorem fc20_g11 : rowOK (gramRow fc20 11 12) 11 12 = true := by decide +kernel

end OLH
