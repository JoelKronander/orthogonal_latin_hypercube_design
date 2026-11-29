import FC21_d

/-! Columns 10–11 of the 21-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc21_c10 : (col fc21 10).Perm (levels 21) := by decide +kernel
theorem fc21_g10 : rowOK (gramRow fc21 10 12) 10 12 = true := by decide +kernel
theorem fc21_c11 : (col fc21 11).Perm (levels 21) := by decide +kernel
theorem fc21_g11 : rowOK (gramRow fc21 11 12) 11 12 = true := by decide +kernel

end OLH
