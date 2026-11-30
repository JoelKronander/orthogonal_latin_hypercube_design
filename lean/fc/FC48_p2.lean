import FC48_d

/-! Columns 20–29 of the 48-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc48_c20 : (col fc48 20).Perm (levels 48) := by decide +kernel
theorem fc48_g20 : rowOK (gramRow fc48 20 40) 20 40 = true := by decide +kernel
theorem fc48_c21 : (col fc48 21).Perm (levels 48) := by decide +kernel
theorem fc48_g21 : rowOK (gramRow fc48 21 40) 21 40 = true := by decide +kernel
theorem fc48_c22 : (col fc48 22).Perm (levels 48) := by decide +kernel
theorem fc48_g22 : rowOK (gramRow fc48 22 40) 22 40 = true := by decide +kernel
theorem fc48_c23 : (col fc48 23).Perm (levels 48) := by decide +kernel
theorem fc48_g23 : rowOK (gramRow fc48 23 40) 23 40 = true := by decide +kernel
theorem fc48_c24 : (col fc48 24).Perm (levels 48) := by decide +kernel
theorem fc48_g24 : rowOK (gramRow fc48 24 40) 24 40 = true := by decide +kernel
theorem fc48_c25 : (col fc48 25).Perm (levels 48) := by decide +kernel
theorem fc48_g25 : rowOK (gramRow fc48 25 40) 25 40 = true := by decide +kernel
theorem fc48_c26 : (col fc48 26).Perm (levels 48) := by decide +kernel
theorem fc48_g26 : rowOK (gramRow fc48 26 40) 26 40 = true := by decide +kernel
theorem fc48_c27 : (col fc48 27).Perm (levels 48) := by decide +kernel
theorem fc48_g27 : rowOK (gramRow fc48 27 40) 27 40 = true := by decide +kernel
theorem fc48_c28 : (col fc48 28).Perm (levels 48) := by decide +kernel
theorem fc48_g28 : rowOK (gramRow fc48 28 40) 28 40 = true := by decide +kernel
theorem fc48_c29 : (col fc48 29).Perm (levels 48) := by decide +kernel
theorem fc48_g29 : rowOK (gramRow fc48 29 40) 29 40 = true := by decide +kernel

end OLH
