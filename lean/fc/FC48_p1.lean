import FC48_d

/-! Columns 10–19 of the 48-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc48_c10 : (col fc48 10).Perm (levels 48) := by decide +kernel
theorem fc48_g10 : rowOK (gramRow fc48 10 40) 10 40 = true := by decide +kernel
theorem fc48_c11 : (col fc48 11).Perm (levels 48) := by decide +kernel
theorem fc48_g11 : rowOK (gramRow fc48 11 40) 11 40 = true := by decide +kernel
theorem fc48_c12 : (col fc48 12).Perm (levels 48) := by decide +kernel
theorem fc48_g12 : rowOK (gramRow fc48 12 40) 12 40 = true := by decide +kernel
theorem fc48_c13 : (col fc48 13).Perm (levels 48) := by decide +kernel
theorem fc48_g13 : rowOK (gramRow fc48 13 40) 13 40 = true := by decide +kernel
theorem fc48_c14 : (col fc48 14).Perm (levels 48) := by decide +kernel
theorem fc48_g14 : rowOK (gramRow fc48 14 40) 14 40 = true := by decide +kernel
theorem fc48_c15 : (col fc48 15).Perm (levels 48) := by decide +kernel
theorem fc48_g15 : rowOK (gramRow fc48 15 40) 15 40 = true := by decide +kernel
theorem fc48_c16 : (col fc48 16).Perm (levels 48) := by decide +kernel
theorem fc48_g16 : rowOK (gramRow fc48 16 40) 16 40 = true := by decide +kernel
theorem fc48_c17 : (col fc48 17).Perm (levels 48) := by decide +kernel
theorem fc48_g17 : rowOK (gramRow fc48 17 40) 17 40 = true := by decide +kernel
theorem fc48_c18 : (col fc48 18).Perm (levels 48) := by decide +kernel
theorem fc48_g18 : rowOK (gramRow fc48 18 40) 18 40 = true := by decide +kernel
theorem fc48_c19 : (col fc48 19).Perm (levels 48) := by decide +kernel
theorem fc48_g19 : rowOK (gramRow fc48 19 40) 19 40 = true := by decide +kernel

end OLH
