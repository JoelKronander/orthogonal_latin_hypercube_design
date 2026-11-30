import FC45_d

/-! Columns 20–29 of the 45-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc45_c20 : (col fc45 20).Perm (levels 45) := by decide +kernel
theorem fc45_g20 : rowOK (gramRow fc45 20 36) 20 36 = true := by decide +kernel
theorem fc45_c21 : (col fc45 21).Perm (levels 45) := by decide +kernel
theorem fc45_g21 : rowOK (gramRow fc45 21 36) 21 36 = true := by decide +kernel
theorem fc45_c22 : (col fc45 22).Perm (levels 45) := by decide +kernel
theorem fc45_g22 : rowOK (gramRow fc45 22 36) 22 36 = true := by decide +kernel
theorem fc45_c23 : (col fc45 23).Perm (levels 45) := by decide +kernel
theorem fc45_g23 : rowOK (gramRow fc45 23 36) 23 36 = true := by decide +kernel
theorem fc45_c24 : (col fc45 24).Perm (levels 45) := by decide +kernel
theorem fc45_g24 : rowOK (gramRow fc45 24 36) 24 36 = true := by decide +kernel
theorem fc45_c25 : (col fc45 25).Perm (levels 45) := by decide +kernel
theorem fc45_g25 : rowOK (gramRow fc45 25 36) 25 36 = true := by decide +kernel
theorem fc45_c26 : (col fc45 26).Perm (levels 45) := by decide +kernel
theorem fc45_g26 : rowOK (gramRow fc45 26 36) 26 36 = true := by decide +kernel
theorem fc45_c27 : (col fc45 27).Perm (levels 45) := by decide +kernel
theorem fc45_g27 : rowOK (gramRow fc45 27 36) 27 36 = true := by decide +kernel
theorem fc45_c28 : (col fc45 28).Perm (levels 45) := by decide +kernel
theorem fc45_g28 : rowOK (gramRow fc45 28 36) 28 36 = true := by decide +kernel
theorem fc45_c29 : (col fc45 29).Perm (levels 45) := by decide +kernel
theorem fc45_g29 : rowOK (gramRow fc45 29 36) 29 36 = true := by decide +kernel

end OLH
