import FC31_d

/-! Columns 10–19 of the 31-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc31_c10 : (col fc31 10).Perm (levels 31) := by decide +kernel
theorem fc31_g10 : rowOK (gramRow fc31 10 24) 10 24 = true := by decide +kernel
theorem fc31_c11 : (col fc31 11).Perm (levels 31) := by decide +kernel
theorem fc31_g11 : rowOK (gramRow fc31 11 24) 11 24 = true := by decide +kernel
theorem fc31_c12 : (col fc31 12).Perm (levels 31) := by decide +kernel
theorem fc31_g12 : rowOK (gramRow fc31 12 24) 12 24 = true := by decide +kernel
theorem fc31_c13 : (col fc31 13).Perm (levels 31) := by decide +kernel
theorem fc31_g13 : rowOK (gramRow fc31 13 24) 13 24 = true := by decide +kernel
theorem fc31_c14 : (col fc31 14).Perm (levels 31) := by decide +kernel
theorem fc31_g14 : rowOK (gramRow fc31 14 24) 14 24 = true := by decide +kernel
theorem fc31_c15 : (col fc31 15).Perm (levels 31) := by decide +kernel
theorem fc31_g15 : rowOK (gramRow fc31 15 24) 15 24 = true := by decide +kernel
theorem fc31_c16 : (col fc31 16).Perm (levels 31) := by decide +kernel
theorem fc31_g16 : rowOK (gramRow fc31 16 24) 16 24 = true := by decide +kernel
theorem fc31_c17 : (col fc31 17).Perm (levels 31) := by decide +kernel
theorem fc31_g17 : rowOK (gramRow fc31 17 24) 17 24 = true := by decide +kernel
theorem fc31_c18 : (col fc31 18).Perm (levels 31) := by decide +kernel
theorem fc31_g18 : rowOK (gramRow fc31 18 24) 18 24 = true := by decide +kernel
theorem fc31_c19 : (col fc31 19).Perm (levels 31) := by decide +kernel
theorem fc31_g19 : rowOK (gramRow fc31 19 24) 19 24 = true := by decide +kernel

end OLH
