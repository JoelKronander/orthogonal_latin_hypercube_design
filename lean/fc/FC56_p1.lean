import FC56_d

/-! Columns 10–19 of the 56-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc56_c10 : (col fc56 10).Perm (levels 56) := by decide +kernel
theorem fc56_g10 : rowOK (gramRow fc56 10 52) 10 52 = true := by decide +kernel
theorem fc56_c11 : (col fc56 11).Perm (levels 56) := by decide +kernel
theorem fc56_g11 : rowOK (gramRow fc56 11 52) 11 52 = true := by decide +kernel
theorem fc56_c12 : (col fc56 12).Perm (levels 56) := by decide +kernel
theorem fc56_g12 : rowOK (gramRow fc56 12 52) 12 52 = true := by decide +kernel
theorem fc56_c13 : (col fc56 13).Perm (levels 56) := by decide +kernel
theorem fc56_g13 : rowOK (gramRow fc56 13 52) 13 52 = true := by decide +kernel
theorem fc56_c14 : (col fc56 14).Perm (levels 56) := by decide +kernel
theorem fc56_g14 : rowOK (gramRow fc56 14 52) 14 52 = true := by decide +kernel
theorem fc56_c15 : (col fc56 15).Perm (levels 56) := by decide +kernel
theorem fc56_g15 : rowOK (gramRow fc56 15 52) 15 52 = true := by decide +kernel
theorem fc56_c16 : (col fc56 16).Perm (levels 56) := by decide +kernel
theorem fc56_g16 : rowOK (gramRow fc56 16 52) 16 52 = true := by decide +kernel
theorem fc56_c17 : (col fc56 17).Perm (levels 56) := by decide +kernel
theorem fc56_g17 : rowOK (gramRow fc56 17 52) 17 52 = true := by decide +kernel
theorem fc56_c18 : (col fc56 18).Perm (levels 56) := by decide +kernel
theorem fc56_g18 : rowOK (gramRow fc56 18 52) 18 52 = true := by decide +kernel
theorem fc56_c19 : (col fc56 19).Perm (levels 56) := by decide +kernel
theorem fc56_g19 : rowOK (gramRow fc56 19 52) 19 52 = true := by decide +kernel

end OLH
