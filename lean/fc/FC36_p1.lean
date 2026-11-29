import FC36_d

/-! Columns 10–19 of the 36-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc36_c10 : (col fc36 10).Perm (levels 36) := by decide +kernel
theorem fc36_g10 : rowOK (gramRow fc36 10 28) 10 28 = true := by decide +kernel
theorem fc36_c11 : (col fc36 11).Perm (levels 36) := by decide +kernel
theorem fc36_g11 : rowOK (gramRow fc36 11 28) 11 28 = true := by decide +kernel
theorem fc36_c12 : (col fc36 12).Perm (levels 36) := by decide +kernel
theorem fc36_g12 : rowOK (gramRow fc36 12 28) 12 28 = true := by decide +kernel
theorem fc36_c13 : (col fc36 13).Perm (levels 36) := by decide +kernel
theorem fc36_g13 : rowOK (gramRow fc36 13 28) 13 28 = true := by decide +kernel
theorem fc36_c14 : (col fc36 14).Perm (levels 36) := by decide +kernel
theorem fc36_g14 : rowOK (gramRow fc36 14 28) 14 28 = true := by decide +kernel
theorem fc36_c15 : (col fc36 15).Perm (levels 36) := by decide +kernel
theorem fc36_g15 : rowOK (gramRow fc36 15 28) 15 28 = true := by decide +kernel
theorem fc36_c16 : (col fc36 16).Perm (levels 36) := by decide +kernel
theorem fc36_g16 : rowOK (gramRow fc36 16 28) 16 28 = true := by decide +kernel
theorem fc36_c17 : (col fc36 17).Perm (levels 36) := by decide +kernel
theorem fc36_g17 : rowOK (gramRow fc36 17 28) 17 28 = true := by decide +kernel
theorem fc36_c18 : (col fc36 18).Perm (levels 36) := by decide +kernel
theorem fc36_g18 : rowOK (gramRow fc36 18 28) 18 28 = true := by decide +kernel
theorem fc36_c19 : (col fc36 19).Perm (levels 36) := by decide +kernel
theorem fc36_g19 : rowOK (gramRow fc36 19 28) 19 28 = true := by decide +kernel

end OLH
