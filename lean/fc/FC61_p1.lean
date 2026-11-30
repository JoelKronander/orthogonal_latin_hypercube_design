import FC61_d

/-! Columns 10–19 of the 61-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc61_c10 : (col fc61 10).Perm (levels 61) := by decide +kernel
theorem fc61_g10 : rowOK (gramRow fc61 10 52) 10 52 = true := by decide +kernel
theorem fc61_c11 : (col fc61 11).Perm (levels 61) := by decide +kernel
theorem fc61_g11 : rowOK (gramRow fc61 11 52) 11 52 = true := by decide +kernel
theorem fc61_c12 : (col fc61 12).Perm (levels 61) := by decide +kernel
theorem fc61_g12 : rowOK (gramRow fc61 12 52) 12 52 = true := by decide +kernel
theorem fc61_c13 : (col fc61 13).Perm (levels 61) := by decide +kernel
theorem fc61_g13 : rowOK (gramRow fc61 13 52) 13 52 = true := by decide +kernel
theorem fc61_c14 : (col fc61 14).Perm (levels 61) := by decide +kernel
theorem fc61_g14 : rowOK (gramRow fc61 14 52) 14 52 = true := by decide +kernel
theorem fc61_c15 : (col fc61 15).Perm (levels 61) := by decide +kernel
theorem fc61_g15 : rowOK (gramRow fc61 15 52) 15 52 = true := by decide +kernel
theorem fc61_c16 : (col fc61 16).Perm (levels 61) := by decide +kernel
theorem fc61_g16 : rowOK (gramRow fc61 16 52) 16 52 = true := by decide +kernel
theorem fc61_c17 : (col fc61 17).Perm (levels 61) := by decide +kernel
theorem fc61_g17 : rowOK (gramRow fc61 17 52) 17 52 = true := by decide +kernel
theorem fc61_c18 : (col fc61 18).Perm (levels 61) := by decide +kernel
theorem fc61_g18 : rowOK (gramRow fc61 18 52) 18 52 = true := by decide +kernel
theorem fc61_c19 : (col fc61 19).Perm (levels 61) := by decide +kernel
theorem fc61_g19 : rowOK (gramRow fc61 19 52) 19 52 = true := by decide +kernel

end OLH
