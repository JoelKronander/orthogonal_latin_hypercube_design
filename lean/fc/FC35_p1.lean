import FC35_d

/-! Columns 10–19 of the 35-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc35_c10 : (col fc35 10).Perm (levels 35) := by decide +kernel
theorem fc35_g10 : rowOK (gramRow fc35 10 28) 10 28 = true := by decide +kernel
theorem fc35_c11 : (col fc35 11).Perm (levels 35) := by decide +kernel
theorem fc35_g11 : rowOK (gramRow fc35 11 28) 11 28 = true := by decide +kernel
theorem fc35_c12 : (col fc35 12).Perm (levels 35) := by decide +kernel
theorem fc35_g12 : rowOK (gramRow fc35 12 28) 12 28 = true := by decide +kernel
theorem fc35_c13 : (col fc35 13).Perm (levels 35) := by decide +kernel
theorem fc35_g13 : rowOK (gramRow fc35 13 28) 13 28 = true := by decide +kernel
theorem fc35_c14 : (col fc35 14).Perm (levels 35) := by decide +kernel
theorem fc35_g14 : rowOK (gramRow fc35 14 28) 14 28 = true := by decide +kernel
theorem fc35_c15 : (col fc35 15).Perm (levels 35) := by decide +kernel
theorem fc35_g15 : rowOK (gramRow fc35 15 28) 15 28 = true := by decide +kernel
theorem fc35_c16 : (col fc35 16).Perm (levels 35) := by decide +kernel
theorem fc35_g16 : rowOK (gramRow fc35 16 28) 16 28 = true := by decide +kernel
theorem fc35_c17 : (col fc35 17).Perm (levels 35) := by decide +kernel
theorem fc35_g17 : rowOK (gramRow fc35 17 28) 17 28 = true := by decide +kernel
theorem fc35_c18 : (col fc35 18).Perm (levels 35) := by decide +kernel
theorem fc35_g18 : rowOK (gramRow fc35 18 28) 18 28 = true := by decide +kernel
theorem fc35_c19 : (col fc35 19).Perm (levels 35) := by decide +kernel
theorem fc35_g19 : rowOK (gramRow fc35 19 28) 19 28 = true := by decide +kernel

end OLH
