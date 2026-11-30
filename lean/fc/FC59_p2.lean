import FC59_d

/-! Columns 20–29 of the 59-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc59_c20 : (col fc59 20).Perm (levels 59) := by decide +kernel
theorem fc59_g20 : rowOK (gramRow fc59 20 48) 20 48 = true := by decide +kernel
theorem fc59_c21 : (col fc59 21).Perm (levels 59) := by decide +kernel
theorem fc59_g21 : rowOK (gramRow fc59 21 48) 21 48 = true := by decide +kernel
theorem fc59_c22 : (col fc59 22).Perm (levels 59) := by decide +kernel
theorem fc59_g22 : rowOK (gramRow fc59 22 48) 22 48 = true := by decide +kernel
theorem fc59_c23 : (col fc59 23).Perm (levels 59) := by decide +kernel
theorem fc59_g23 : rowOK (gramRow fc59 23 48) 23 48 = true := by decide +kernel
theorem fc59_c24 : (col fc59 24).Perm (levels 59) := by decide +kernel
theorem fc59_g24 : rowOK (gramRow fc59 24 48) 24 48 = true := by decide +kernel
theorem fc59_c25 : (col fc59 25).Perm (levels 59) := by decide +kernel
theorem fc59_g25 : rowOK (gramRow fc59 25 48) 25 48 = true := by decide +kernel
theorem fc59_c26 : (col fc59 26).Perm (levels 59) := by decide +kernel
theorem fc59_g26 : rowOK (gramRow fc59 26 48) 26 48 = true := by decide +kernel
theorem fc59_c27 : (col fc59 27).Perm (levels 59) := by decide +kernel
theorem fc59_g27 : rowOK (gramRow fc59 27 48) 27 48 = true := by decide +kernel
theorem fc59_c28 : (col fc59 28).Perm (levels 59) := by decide +kernel
theorem fc59_g28 : rowOK (gramRow fc59 28 48) 28 48 = true := by decide +kernel
theorem fc59_c29 : (col fc59 29).Perm (levels 59) := by decide +kernel
theorem fc59_g29 : rowOK (gramRow fc59 29 48) 29 48 = true := by decide +kernel

end OLH
