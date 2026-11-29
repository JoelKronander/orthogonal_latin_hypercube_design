import FC59_d

/-! Columns 10–19 of the 59-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc59_c10 : (col fc59 10).Perm (levels 59) := by decide +kernel
theorem fc59_g10 : rowOK (gramRow fc59 10 48) 10 48 = true := by decide +kernel
theorem fc59_c11 : (col fc59 11).Perm (levels 59) := by decide +kernel
theorem fc59_g11 : rowOK (gramRow fc59 11 48) 11 48 = true := by decide +kernel
theorem fc59_c12 : (col fc59 12).Perm (levels 59) := by decide +kernel
theorem fc59_g12 : rowOK (gramRow fc59 12 48) 12 48 = true := by decide +kernel
theorem fc59_c13 : (col fc59 13).Perm (levels 59) := by decide +kernel
theorem fc59_g13 : rowOK (gramRow fc59 13 48) 13 48 = true := by decide +kernel
theorem fc59_c14 : (col fc59 14).Perm (levels 59) := by decide +kernel
theorem fc59_g14 : rowOK (gramRow fc59 14 48) 14 48 = true := by decide +kernel
theorem fc59_c15 : (col fc59 15).Perm (levels 59) := by decide +kernel
theorem fc59_g15 : rowOK (gramRow fc59 15 48) 15 48 = true := by decide +kernel
theorem fc59_c16 : (col fc59 16).Perm (levels 59) := by decide +kernel
theorem fc59_g16 : rowOK (gramRow fc59 16 48) 16 48 = true := by decide +kernel
theorem fc59_c17 : (col fc59 17).Perm (levels 59) := by decide +kernel
theorem fc59_g17 : rowOK (gramRow fc59 17 48) 17 48 = true := by decide +kernel
theorem fc59_c18 : (col fc59 18).Perm (levels 59) := by decide +kernel
theorem fc59_g18 : rowOK (gramRow fc59 18 48) 18 48 = true := by decide +kernel
theorem fc59_c19 : (col fc59 19).Perm (levels 59) := by decide +kernel
theorem fc59_g19 : rowOK (gramRow fc59 19 48) 19 48 = true := by decide +kernel

end OLH
