import FC29_d

/-! Columns 10–19 of the 29-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc29_c10 : (col fc29 10).Perm (levels 29) := by decide +kernel
theorem fc29_g10 : rowOK (gramRow fc29 10 24) 10 24 = true := by decide +kernel
theorem fc29_c11 : (col fc29 11).Perm (levels 29) := by decide +kernel
theorem fc29_g11 : rowOK (gramRow fc29 11 24) 11 24 = true := by decide +kernel
theorem fc29_c12 : (col fc29 12).Perm (levels 29) := by decide +kernel
theorem fc29_g12 : rowOK (gramRow fc29 12 24) 12 24 = true := by decide +kernel
theorem fc29_c13 : (col fc29 13).Perm (levels 29) := by decide +kernel
theorem fc29_g13 : rowOK (gramRow fc29 13 24) 13 24 = true := by decide +kernel
theorem fc29_c14 : (col fc29 14).Perm (levels 29) := by decide +kernel
theorem fc29_g14 : rowOK (gramRow fc29 14 24) 14 24 = true := by decide +kernel
theorem fc29_c15 : (col fc29 15).Perm (levels 29) := by decide +kernel
theorem fc29_g15 : rowOK (gramRow fc29 15 24) 15 24 = true := by decide +kernel
theorem fc29_c16 : (col fc29 16).Perm (levels 29) := by decide +kernel
theorem fc29_g16 : rowOK (gramRow fc29 16 24) 16 24 = true := by decide +kernel
theorem fc29_c17 : (col fc29 17).Perm (levels 29) := by decide +kernel
theorem fc29_g17 : rowOK (gramRow fc29 17 24) 17 24 = true := by decide +kernel
theorem fc29_c18 : (col fc29 18).Perm (levels 29) := by decide +kernel
theorem fc29_g18 : rowOK (gramRow fc29 18 24) 18 24 = true := by decide +kernel
theorem fc29_c19 : (col fc29 19).Perm (levels 29) := by decide +kernel
theorem fc29_g19 : rowOK (gramRow fc29 19 24) 19 24 = true := by decide +kernel

end OLH
