import FC25_d

/-! Columns 10–15 of the 25-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc25_c10 : (col fc25 10).Perm (levels 25) := by decide +kernel
theorem fc25_g10 : rowOK (gramRow fc25 10 16) 10 16 = true := by decide +kernel
theorem fc25_c11 : (col fc25 11).Perm (levels 25) := by decide +kernel
theorem fc25_g11 : rowOK (gramRow fc25 11 16) 11 16 = true := by decide +kernel
theorem fc25_c12 : (col fc25 12).Perm (levels 25) := by decide +kernel
theorem fc25_g12 : rowOK (gramRow fc25 12 16) 12 16 = true := by decide +kernel
theorem fc25_c13 : (col fc25 13).Perm (levels 25) := by decide +kernel
theorem fc25_g13 : rowOK (gramRow fc25 13 16) 13 16 = true := by decide +kernel
theorem fc25_c14 : (col fc25 14).Perm (levels 25) := by decide +kernel
theorem fc25_g14 : rowOK (gramRow fc25 14 16) 14 16 = true := by decide +kernel
theorem fc25_c15 : (col fc25 15).Perm (levels 25) := by decide +kernel
theorem fc25_g15 : rowOK (gramRow fc25 15 16) 15 16 = true := by decide +kernel

end OLH
