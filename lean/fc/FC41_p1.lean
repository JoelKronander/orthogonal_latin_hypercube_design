import FC41_d

/-! Columns 10–19 of the 41-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc41_c10 : (col fc41 10).Perm (levels 41) := by decide +kernel
theorem fc41_g10 : rowOK (gramRow fc41 10 36) 10 36 = true := by decide +kernel
theorem fc41_c11 : (col fc41 11).Perm (levels 41) := by decide +kernel
theorem fc41_g11 : rowOK (gramRow fc41 11 36) 11 36 = true := by decide +kernel
theorem fc41_c12 : (col fc41 12).Perm (levels 41) := by decide +kernel
theorem fc41_g12 : rowOK (gramRow fc41 12 36) 12 36 = true := by decide +kernel
theorem fc41_c13 : (col fc41 13).Perm (levels 41) := by decide +kernel
theorem fc41_g13 : rowOK (gramRow fc41 13 36) 13 36 = true := by decide +kernel
theorem fc41_c14 : (col fc41 14).Perm (levels 41) := by decide +kernel
theorem fc41_g14 : rowOK (gramRow fc41 14 36) 14 36 = true := by decide +kernel
theorem fc41_c15 : (col fc41 15).Perm (levels 41) := by decide +kernel
theorem fc41_g15 : rowOK (gramRow fc41 15 36) 15 36 = true := by decide +kernel
theorem fc41_c16 : (col fc41 16).Perm (levels 41) := by decide +kernel
theorem fc41_g16 : rowOK (gramRow fc41 16 36) 16 36 = true := by decide +kernel
theorem fc41_c17 : (col fc41 17).Perm (levels 41) := by decide +kernel
theorem fc41_g17 : rowOK (gramRow fc41 17 36) 17 36 = true := by decide +kernel
theorem fc41_c18 : (col fc41 18).Perm (levels 41) := by decide +kernel
theorem fc41_g18 : rowOK (gramRow fc41 18 36) 18 36 = true := by decide +kernel
theorem fc41_c19 : (col fc41 19).Perm (levels 41) := by decide +kernel
theorem fc41_g19 : rowOK (gramRow fc41 19 36) 19 36 = true := by decide +kernel

end OLH
