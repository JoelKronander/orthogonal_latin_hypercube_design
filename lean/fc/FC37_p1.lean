import FC37_d

/-! Columns 10–19 of the 37-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc37_c10 : (col fc37 10).Perm (levels 37) := by decide +kernel
theorem fc37_g10 : rowOK (gramRow fc37 10 28) 10 28 = true := by decide +kernel
theorem fc37_c11 : (col fc37 11).Perm (levels 37) := by decide +kernel
theorem fc37_g11 : rowOK (gramRow fc37 11 28) 11 28 = true := by decide +kernel
theorem fc37_c12 : (col fc37 12).Perm (levels 37) := by decide +kernel
theorem fc37_g12 : rowOK (gramRow fc37 12 28) 12 28 = true := by decide +kernel
theorem fc37_c13 : (col fc37 13).Perm (levels 37) := by decide +kernel
theorem fc37_g13 : rowOK (gramRow fc37 13 28) 13 28 = true := by decide +kernel
theorem fc37_c14 : (col fc37 14).Perm (levels 37) := by decide +kernel
theorem fc37_g14 : rowOK (gramRow fc37 14 28) 14 28 = true := by decide +kernel
theorem fc37_c15 : (col fc37 15).Perm (levels 37) := by decide +kernel
theorem fc37_g15 : rowOK (gramRow fc37 15 28) 15 28 = true := by decide +kernel
theorem fc37_c16 : (col fc37 16).Perm (levels 37) := by decide +kernel
theorem fc37_g16 : rowOK (gramRow fc37 16 28) 16 28 = true := by decide +kernel
theorem fc37_c17 : (col fc37 17).Perm (levels 37) := by decide +kernel
theorem fc37_g17 : rowOK (gramRow fc37 17 28) 17 28 = true := by decide +kernel
theorem fc37_c18 : (col fc37 18).Perm (levels 37) := by decide +kernel
theorem fc37_g18 : rowOK (gramRow fc37 18 28) 18 28 = true := by decide +kernel
theorem fc37_c19 : (col fc37 19).Perm (levels 37) := by decide +kernel
theorem fc37_g19 : rowOK (gramRow fc37 19 28) 19 28 = true := by decide +kernel

end OLH
