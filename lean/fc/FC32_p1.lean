import FC32_d

/-! Columns 10–19 of the 32-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc32_c10 : (col fc32 10).Perm (levels 32) := by decide +kernel
theorem fc32_g10 : rowOK (gramRow fc32 10 28) 10 28 = true := by decide +kernel
theorem fc32_c11 : (col fc32 11).Perm (levels 32) := by decide +kernel
theorem fc32_g11 : rowOK (gramRow fc32 11 28) 11 28 = true := by decide +kernel
theorem fc32_c12 : (col fc32 12).Perm (levels 32) := by decide +kernel
theorem fc32_g12 : rowOK (gramRow fc32 12 28) 12 28 = true := by decide +kernel
theorem fc32_c13 : (col fc32 13).Perm (levels 32) := by decide +kernel
theorem fc32_g13 : rowOK (gramRow fc32 13 28) 13 28 = true := by decide +kernel
theorem fc32_c14 : (col fc32 14).Perm (levels 32) := by decide +kernel
theorem fc32_g14 : rowOK (gramRow fc32 14 28) 14 28 = true := by decide +kernel
theorem fc32_c15 : (col fc32 15).Perm (levels 32) := by decide +kernel
theorem fc32_g15 : rowOK (gramRow fc32 15 28) 15 28 = true := by decide +kernel
theorem fc32_c16 : (col fc32 16).Perm (levels 32) := by decide +kernel
theorem fc32_g16 : rowOK (gramRow fc32 16 28) 16 28 = true := by decide +kernel
theorem fc32_c17 : (col fc32 17).Perm (levels 32) := by decide +kernel
theorem fc32_g17 : rowOK (gramRow fc32 17 28) 17 28 = true := by decide +kernel
theorem fc32_c18 : (col fc32 18).Perm (levels 32) := by decide +kernel
theorem fc32_g18 : rowOK (gramRow fc32 18 28) 18 28 = true := by decide +kernel
theorem fc32_c19 : (col fc32 19).Perm (levels 32) := by decide +kernel
theorem fc32_g19 : rowOK (gramRow fc32 19 28) 19 28 = true := by decide +kernel

end OLH
