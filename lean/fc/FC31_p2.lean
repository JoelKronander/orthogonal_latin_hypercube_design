import FC31_d

/-! Columns 20–23 of the 31-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc31_c20 : (col fc31 20).Perm (levels 31) := by decide +kernel
theorem fc31_g20 : rowOK (gramRow fc31 20 24) 20 24 = true := by decide +kernel
theorem fc31_c21 : (col fc31 21).Perm (levels 31) := by decide +kernel
theorem fc31_g21 : rowOK (gramRow fc31 21 24) 21 24 = true := by decide +kernel
theorem fc31_c22 : (col fc31 22).Perm (levels 31) := by decide +kernel
theorem fc31_g22 : rowOK (gramRow fc31 22 24) 22 24 = true := by decide +kernel
theorem fc31_c23 : (col fc31 23).Perm (levels 31) := by decide +kernel
theorem fc31_g23 : rowOK (gramRow fc31 23 24) 23 24 = true := by decide +kernel

end OLH
