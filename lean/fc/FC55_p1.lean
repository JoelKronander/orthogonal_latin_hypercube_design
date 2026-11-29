import FC55_d

/-! Columns 10–19 of the 55-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc55_c10 : (col fc55 10).Perm (levels 55) := by decide +kernel
theorem fc55_g10 : rowOK (gramRow fc55 10 48) 10 48 = true := by decide +kernel
theorem fc55_c11 : (col fc55 11).Perm (levels 55) := by decide +kernel
theorem fc55_g11 : rowOK (gramRow fc55 11 48) 11 48 = true := by decide +kernel
theorem fc55_c12 : (col fc55 12).Perm (levels 55) := by decide +kernel
theorem fc55_g12 : rowOK (gramRow fc55 12 48) 12 48 = true := by decide +kernel
theorem fc55_c13 : (col fc55 13).Perm (levels 55) := by decide +kernel
theorem fc55_g13 : rowOK (gramRow fc55 13 48) 13 48 = true := by decide +kernel
theorem fc55_c14 : (col fc55 14).Perm (levels 55) := by decide +kernel
theorem fc55_g14 : rowOK (gramRow fc55 14 48) 14 48 = true := by decide +kernel
theorem fc55_c15 : (col fc55 15).Perm (levels 55) := by decide +kernel
theorem fc55_g15 : rowOK (gramRow fc55 15 48) 15 48 = true := by decide +kernel
theorem fc55_c16 : (col fc55 16).Perm (levels 55) := by decide +kernel
theorem fc55_g16 : rowOK (gramRow fc55 16 48) 16 48 = true := by decide +kernel
theorem fc55_c17 : (col fc55 17).Perm (levels 55) := by decide +kernel
theorem fc55_g17 : rowOK (gramRow fc55 17 48) 17 48 = true := by decide +kernel
theorem fc55_c18 : (col fc55 18).Perm (levels 55) := by decide +kernel
theorem fc55_g18 : rowOK (gramRow fc55 18 48) 18 48 = true := by decide +kernel
theorem fc55_c19 : (col fc55 19).Perm (levels 55) := by decide +kernel
theorem fc55_g19 : rowOK (gramRow fc55 19 48) 19 48 = true := by decide +kernel

end OLH
