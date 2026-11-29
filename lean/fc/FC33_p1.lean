import FC33_d

/-! Columns 10–19 of the 33-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc33_c10 : (col fc33 10).Perm (levels 33) := by decide +kernel
theorem fc33_g10 : rowOK (gramRow fc33 10 28) 10 28 = true := by decide +kernel
theorem fc33_c11 : (col fc33 11).Perm (levels 33) := by decide +kernel
theorem fc33_g11 : rowOK (gramRow fc33 11 28) 11 28 = true := by decide +kernel
theorem fc33_c12 : (col fc33 12).Perm (levels 33) := by decide +kernel
theorem fc33_g12 : rowOK (gramRow fc33 12 28) 12 28 = true := by decide +kernel
theorem fc33_c13 : (col fc33 13).Perm (levels 33) := by decide +kernel
theorem fc33_g13 : rowOK (gramRow fc33 13 28) 13 28 = true := by decide +kernel
theorem fc33_c14 : (col fc33 14).Perm (levels 33) := by decide +kernel
theorem fc33_g14 : rowOK (gramRow fc33 14 28) 14 28 = true := by decide +kernel
theorem fc33_c15 : (col fc33 15).Perm (levels 33) := by decide +kernel
theorem fc33_g15 : rowOK (gramRow fc33 15 28) 15 28 = true := by decide +kernel
theorem fc33_c16 : (col fc33 16).Perm (levels 33) := by decide +kernel
theorem fc33_g16 : rowOK (gramRow fc33 16 28) 16 28 = true := by decide +kernel
theorem fc33_c17 : (col fc33 17).Perm (levels 33) := by decide +kernel
theorem fc33_g17 : rowOK (gramRow fc33 17 28) 17 28 = true := by decide +kernel
theorem fc33_c18 : (col fc33 18).Perm (levels 33) := by decide +kernel
theorem fc33_g18 : rowOK (gramRow fc33 18 28) 18 28 = true := by decide +kernel
theorem fc33_c19 : (col fc33 19).Perm (levels 33) := by decide +kernel
theorem fc33_g19 : rowOK (gramRow fc33 19 28) 19 28 = true := by decide +kernel

end OLH
