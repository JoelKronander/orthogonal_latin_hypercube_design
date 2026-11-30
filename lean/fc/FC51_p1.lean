import FC51_d

/-! Columns 10–19 of the 51-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc51_c10 : (col fc51 10).Perm (levels 51) := by decide +kernel
theorem fc51_g10 : rowOK (gramRow fc51 10 44) 10 44 = true := by decide +kernel
theorem fc51_c11 : (col fc51 11).Perm (levels 51) := by decide +kernel
theorem fc51_g11 : rowOK (gramRow fc51 11 44) 11 44 = true := by decide +kernel
theorem fc51_c12 : (col fc51 12).Perm (levels 51) := by decide +kernel
theorem fc51_g12 : rowOK (gramRow fc51 12 44) 12 44 = true := by decide +kernel
theorem fc51_c13 : (col fc51 13).Perm (levels 51) := by decide +kernel
theorem fc51_g13 : rowOK (gramRow fc51 13 44) 13 44 = true := by decide +kernel
theorem fc51_c14 : (col fc51 14).Perm (levels 51) := by decide +kernel
theorem fc51_g14 : rowOK (gramRow fc51 14 44) 14 44 = true := by decide +kernel
theorem fc51_c15 : (col fc51 15).Perm (levels 51) := by decide +kernel
theorem fc51_g15 : rowOK (gramRow fc51 15 44) 15 44 = true := by decide +kernel
theorem fc51_c16 : (col fc51 16).Perm (levels 51) := by decide +kernel
theorem fc51_g16 : rowOK (gramRow fc51 16 44) 16 44 = true := by decide +kernel
theorem fc51_c17 : (col fc51 17).Perm (levels 51) := by decide +kernel
theorem fc51_g17 : rowOK (gramRow fc51 17 44) 17 44 = true := by decide +kernel
theorem fc51_c18 : (col fc51 18).Perm (levels 51) := by decide +kernel
theorem fc51_g18 : rowOK (gramRow fc51 18 44) 18 44 = true := by decide +kernel
theorem fc51_c19 : (col fc51 19).Perm (levels 51) := by decide +kernel
theorem fc51_g19 : rowOK (gramRow fc51 19 44) 19 44 = true := by decide +kernel

end OLH
