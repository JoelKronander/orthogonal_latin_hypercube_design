import FC39_d

/-! Columns 10–19 of the 39-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc39_c10 : (col fc39 10).Perm (levels 39) := by decide +kernel
theorem fc39_g10 : rowOK (gramRow fc39 10 32) 10 32 = true := by decide +kernel
theorem fc39_c11 : (col fc39 11).Perm (levels 39) := by decide +kernel
theorem fc39_g11 : rowOK (gramRow fc39 11 32) 11 32 = true := by decide +kernel
theorem fc39_c12 : (col fc39 12).Perm (levels 39) := by decide +kernel
theorem fc39_g12 : rowOK (gramRow fc39 12 32) 12 32 = true := by decide +kernel
theorem fc39_c13 : (col fc39 13).Perm (levels 39) := by decide +kernel
theorem fc39_g13 : rowOK (gramRow fc39 13 32) 13 32 = true := by decide +kernel
theorem fc39_c14 : (col fc39 14).Perm (levels 39) := by decide +kernel
theorem fc39_g14 : rowOK (gramRow fc39 14 32) 14 32 = true := by decide +kernel
theorem fc39_c15 : (col fc39 15).Perm (levels 39) := by decide +kernel
theorem fc39_g15 : rowOK (gramRow fc39 15 32) 15 32 = true := by decide +kernel
theorem fc39_c16 : (col fc39 16).Perm (levels 39) := by decide +kernel
theorem fc39_g16 : rowOK (gramRow fc39 16 32) 16 32 = true := by decide +kernel
theorem fc39_c17 : (col fc39 17).Perm (levels 39) := by decide +kernel
theorem fc39_g17 : rowOK (gramRow fc39 17 32) 17 32 = true := by decide +kernel
theorem fc39_c18 : (col fc39 18).Perm (levels 39) := by decide +kernel
theorem fc39_g18 : rowOK (gramRow fc39 18 32) 18 32 = true := by decide +kernel
theorem fc39_c19 : (col fc39 19).Perm (levels 39) := by decide +kernel
theorem fc39_g19 : rowOK (gramRow fc39 19 32) 19 32 = true := by decide +kernel

end OLH
