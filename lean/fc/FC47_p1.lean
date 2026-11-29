import FC47_d

/-! Columns 10–19 of the 47-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc47_c10 : (col fc47 10).Perm (levels 47) := by decide +kernel
theorem fc47_g10 : rowOK (gramRow fc47 10 40) 10 40 = true := by decide +kernel
theorem fc47_c11 : (col fc47 11).Perm (levels 47) := by decide +kernel
theorem fc47_g11 : rowOK (gramRow fc47 11 40) 11 40 = true := by decide +kernel
theorem fc47_c12 : (col fc47 12).Perm (levels 47) := by decide +kernel
theorem fc47_g12 : rowOK (gramRow fc47 12 40) 12 40 = true := by decide +kernel
theorem fc47_c13 : (col fc47 13).Perm (levels 47) := by decide +kernel
theorem fc47_g13 : rowOK (gramRow fc47 13 40) 13 40 = true := by decide +kernel
theorem fc47_c14 : (col fc47 14).Perm (levels 47) := by decide +kernel
theorem fc47_g14 : rowOK (gramRow fc47 14 40) 14 40 = true := by decide +kernel
theorem fc47_c15 : (col fc47 15).Perm (levels 47) := by decide +kernel
theorem fc47_g15 : rowOK (gramRow fc47 15 40) 15 40 = true := by decide +kernel
theorem fc47_c16 : (col fc47 16).Perm (levels 47) := by decide +kernel
theorem fc47_g16 : rowOK (gramRow fc47 16 40) 16 40 = true := by decide +kernel
theorem fc47_c17 : (col fc47 17).Perm (levels 47) := by decide +kernel
theorem fc47_g17 : rowOK (gramRow fc47 17 40) 17 40 = true := by decide +kernel
theorem fc47_c18 : (col fc47 18).Perm (levels 47) := by decide +kernel
theorem fc47_g18 : rowOK (gramRow fc47 18 40) 18 40 = true := by decide +kernel
theorem fc47_c19 : (col fc47 19).Perm (levels 47) := by decide +kernel
theorem fc47_g19 : rowOK (gramRow fc47 19 40) 19 40 = true := by decide +kernel

end OLH
