import FC47_d

/-! Columns 20–29 of the 47-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc47_c20 : (col fc47 20).Perm (levels 47) := by decide +kernel
theorem fc47_g20 : rowOK (gramRow fc47 20 40) 20 40 = true := by decide +kernel
theorem fc47_c21 : (col fc47 21).Perm (levels 47) := by decide +kernel
theorem fc47_g21 : rowOK (gramRow fc47 21 40) 21 40 = true := by decide +kernel
theorem fc47_c22 : (col fc47 22).Perm (levels 47) := by decide +kernel
theorem fc47_g22 : rowOK (gramRow fc47 22 40) 22 40 = true := by decide +kernel
theorem fc47_c23 : (col fc47 23).Perm (levels 47) := by decide +kernel
theorem fc47_g23 : rowOK (gramRow fc47 23 40) 23 40 = true := by decide +kernel
theorem fc47_c24 : (col fc47 24).Perm (levels 47) := by decide +kernel
theorem fc47_g24 : rowOK (gramRow fc47 24 40) 24 40 = true := by decide +kernel
theorem fc47_c25 : (col fc47 25).Perm (levels 47) := by decide +kernel
theorem fc47_g25 : rowOK (gramRow fc47 25 40) 25 40 = true := by decide +kernel
theorem fc47_c26 : (col fc47 26).Perm (levels 47) := by decide +kernel
theorem fc47_g26 : rowOK (gramRow fc47 26 40) 26 40 = true := by decide +kernel
theorem fc47_c27 : (col fc47 27).Perm (levels 47) := by decide +kernel
theorem fc47_g27 : rowOK (gramRow fc47 27 40) 27 40 = true := by decide +kernel
theorem fc47_c28 : (col fc47 28).Perm (levels 47) := by decide +kernel
theorem fc47_g28 : rowOK (gramRow fc47 28 40) 28 40 = true := by decide +kernel
theorem fc47_c29 : (col fc47 29).Perm (levels 47) := by decide +kernel
theorem fc47_g29 : rowOK (gramRow fc47 29 40) 29 40 = true := by decide +kernel

end OLH
