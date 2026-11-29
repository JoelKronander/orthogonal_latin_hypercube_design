import FC57_d

/-! Columns 10–19 of the 57-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc57_c10 : (col fc57 10).Perm (levels 57) := by decide +kernel
theorem fc57_g10 : rowOK (gramRow fc57 10 52) 10 52 = true := by decide +kernel
theorem fc57_c11 : (col fc57 11).Perm (levels 57) := by decide +kernel
theorem fc57_g11 : rowOK (gramRow fc57 11 52) 11 52 = true := by decide +kernel
theorem fc57_c12 : (col fc57 12).Perm (levels 57) := by decide +kernel
theorem fc57_g12 : rowOK (gramRow fc57 12 52) 12 52 = true := by decide +kernel
theorem fc57_c13 : (col fc57 13).Perm (levels 57) := by decide +kernel
theorem fc57_g13 : rowOK (gramRow fc57 13 52) 13 52 = true := by decide +kernel
theorem fc57_c14 : (col fc57 14).Perm (levels 57) := by decide +kernel
theorem fc57_g14 : rowOK (gramRow fc57 14 52) 14 52 = true := by decide +kernel
theorem fc57_c15 : (col fc57 15).Perm (levels 57) := by decide +kernel
theorem fc57_g15 : rowOK (gramRow fc57 15 52) 15 52 = true := by decide +kernel
theorem fc57_c16 : (col fc57 16).Perm (levels 57) := by decide +kernel
theorem fc57_g16 : rowOK (gramRow fc57 16 52) 16 52 = true := by decide +kernel
theorem fc57_c17 : (col fc57 17).Perm (levels 57) := by decide +kernel
theorem fc57_g17 : rowOK (gramRow fc57 17 52) 17 52 = true := by decide +kernel
theorem fc57_c18 : (col fc57 18).Perm (levels 57) := by decide +kernel
theorem fc57_g18 : rowOK (gramRow fc57 18 52) 18 52 = true := by decide +kernel
theorem fc57_c19 : (col fc57 19).Perm (levels 57) := by decide +kernel
theorem fc57_g19 : rowOK (gramRow fc57 19 52) 19 52 = true := by decide +kernel

end OLH
