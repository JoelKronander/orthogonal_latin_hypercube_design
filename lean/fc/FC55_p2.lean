import FC55_d

/-! Columns 20–29 of the 55-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc55_c20 : (col fc55 20).Perm (levels 55) := by decide +kernel
theorem fc55_g20 : rowOK (gramRow fc55 20 48) 20 48 = true := by decide +kernel
theorem fc55_c21 : (col fc55 21).Perm (levels 55) := by decide +kernel
theorem fc55_g21 : rowOK (gramRow fc55 21 48) 21 48 = true := by decide +kernel
theorem fc55_c22 : (col fc55 22).Perm (levels 55) := by decide +kernel
theorem fc55_g22 : rowOK (gramRow fc55 22 48) 22 48 = true := by decide +kernel
theorem fc55_c23 : (col fc55 23).Perm (levels 55) := by decide +kernel
theorem fc55_g23 : rowOK (gramRow fc55 23 48) 23 48 = true := by decide +kernel
theorem fc55_c24 : (col fc55 24).Perm (levels 55) := by decide +kernel
theorem fc55_g24 : rowOK (gramRow fc55 24 48) 24 48 = true := by decide +kernel
theorem fc55_c25 : (col fc55 25).Perm (levels 55) := by decide +kernel
theorem fc55_g25 : rowOK (gramRow fc55 25 48) 25 48 = true := by decide +kernel
theorem fc55_c26 : (col fc55 26).Perm (levels 55) := by decide +kernel
theorem fc55_g26 : rowOK (gramRow fc55 26 48) 26 48 = true := by decide +kernel
theorem fc55_c27 : (col fc55 27).Perm (levels 55) := by decide +kernel
theorem fc55_g27 : rowOK (gramRow fc55 27 48) 27 48 = true := by decide +kernel
theorem fc55_c28 : (col fc55 28).Perm (levels 55) := by decide +kernel
theorem fc55_g28 : rowOK (gramRow fc55 28 48) 28 48 = true := by decide +kernel
theorem fc55_c29 : (col fc55 29).Perm (levels 55) := by decide +kernel
theorem fc55_g29 : rowOK (gramRow fc55 29 48) 29 48 = true := by decide +kernel

end OLH
