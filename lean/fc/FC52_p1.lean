import FC52_d

/-! Columns 10–19 of the 52-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc52_c10 : (col fc52 10).Perm (levels 52) := by decide +kernel
theorem fc52_g10 : rowOK (gramRow fc52 10 48) 10 48 = true := by decide +kernel
theorem fc52_c11 : (col fc52 11).Perm (levels 52) := by decide +kernel
theorem fc52_g11 : rowOK (gramRow fc52 11 48) 11 48 = true := by decide +kernel
theorem fc52_c12 : (col fc52 12).Perm (levels 52) := by decide +kernel
theorem fc52_g12 : rowOK (gramRow fc52 12 48) 12 48 = true := by decide +kernel
theorem fc52_c13 : (col fc52 13).Perm (levels 52) := by decide +kernel
theorem fc52_g13 : rowOK (gramRow fc52 13 48) 13 48 = true := by decide +kernel
theorem fc52_c14 : (col fc52 14).Perm (levels 52) := by decide +kernel
theorem fc52_g14 : rowOK (gramRow fc52 14 48) 14 48 = true := by decide +kernel
theorem fc52_c15 : (col fc52 15).Perm (levels 52) := by decide +kernel
theorem fc52_g15 : rowOK (gramRow fc52 15 48) 15 48 = true := by decide +kernel
theorem fc52_c16 : (col fc52 16).Perm (levels 52) := by decide +kernel
theorem fc52_g16 : rowOK (gramRow fc52 16 48) 16 48 = true := by decide +kernel
theorem fc52_c17 : (col fc52 17).Perm (levels 52) := by decide +kernel
theorem fc52_g17 : rowOK (gramRow fc52 17 48) 17 48 = true := by decide +kernel
theorem fc52_c18 : (col fc52 18).Perm (levels 52) := by decide +kernel
theorem fc52_g18 : rowOK (gramRow fc52 18 48) 18 48 = true := by decide +kernel
theorem fc52_c19 : (col fc52 19).Perm (levels 52) := by decide +kernel
theorem fc52_g19 : rowOK (gramRow fc52 19 48) 19 48 = true := by decide +kernel

end OLH
