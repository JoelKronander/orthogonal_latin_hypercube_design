import FC60_d

/-! Columns 10–19 of the 60-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc60_c10 : (col fc60 10).Perm (levels 60) := by decide +kernel
theorem fc60_g10 : rowOK (gramRow fc60 10 52) 10 52 = true := by decide +kernel
theorem fc60_c11 : (col fc60 11).Perm (levels 60) := by decide +kernel
theorem fc60_g11 : rowOK (gramRow fc60 11 52) 11 52 = true := by decide +kernel
theorem fc60_c12 : (col fc60 12).Perm (levels 60) := by decide +kernel
theorem fc60_g12 : rowOK (gramRow fc60 12 52) 12 52 = true := by decide +kernel
theorem fc60_c13 : (col fc60 13).Perm (levels 60) := by decide +kernel
theorem fc60_g13 : rowOK (gramRow fc60 13 52) 13 52 = true := by decide +kernel
theorem fc60_c14 : (col fc60 14).Perm (levels 60) := by decide +kernel
theorem fc60_g14 : rowOK (gramRow fc60 14 52) 14 52 = true := by decide +kernel
theorem fc60_c15 : (col fc60 15).Perm (levels 60) := by decide +kernel
theorem fc60_g15 : rowOK (gramRow fc60 15 52) 15 52 = true := by decide +kernel
theorem fc60_c16 : (col fc60 16).Perm (levels 60) := by decide +kernel
theorem fc60_g16 : rowOK (gramRow fc60 16 52) 16 52 = true := by decide +kernel
theorem fc60_c17 : (col fc60 17).Perm (levels 60) := by decide +kernel
theorem fc60_g17 : rowOK (gramRow fc60 17 52) 17 52 = true := by decide +kernel
theorem fc60_c18 : (col fc60 18).Perm (levels 60) := by decide +kernel
theorem fc60_g18 : rowOK (gramRow fc60 18 52) 18 52 = true := by decide +kernel
theorem fc60_c19 : (col fc60 19).Perm (levels 60) := by decide +kernel
theorem fc60_g19 : rowOK (gramRow fc60 19 52) 19 52 = true := by decide +kernel

end OLH
