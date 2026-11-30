import FC52_d

/-! Columns 20–29 of the 52-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc52_c20 : (col fc52 20).Perm (levels 52) := by decide +kernel
theorem fc52_g20 : rowOK (gramRow fc52 20 48) 20 48 = true := by decide +kernel
theorem fc52_c21 : (col fc52 21).Perm (levels 52) := by decide +kernel
theorem fc52_g21 : rowOK (gramRow fc52 21 48) 21 48 = true := by decide +kernel
theorem fc52_c22 : (col fc52 22).Perm (levels 52) := by decide +kernel
theorem fc52_g22 : rowOK (gramRow fc52 22 48) 22 48 = true := by decide +kernel
theorem fc52_c23 : (col fc52 23).Perm (levels 52) := by decide +kernel
theorem fc52_g23 : rowOK (gramRow fc52 23 48) 23 48 = true := by decide +kernel
theorem fc52_c24 : (col fc52 24).Perm (levels 52) := by decide +kernel
theorem fc52_g24 : rowOK (gramRow fc52 24 48) 24 48 = true := by decide +kernel
theorem fc52_c25 : (col fc52 25).Perm (levels 52) := by decide +kernel
theorem fc52_g25 : rowOK (gramRow fc52 25 48) 25 48 = true := by decide +kernel
theorem fc52_c26 : (col fc52 26).Perm (levels 52) := by decide +kernel
theorem fc52_g26 : rowOK (gramRow fc52 26 48) 26 48 = true := by decide +kernel
theorem fc52_c27 : (col fc52 27).Perm (levels 52) := by decide +kernel
theorem fc52_g27 : rowOK (gramRow fc52 27 48) 27 48 = true := by decide +kernel
theorem fc52_c28 : (col fc52 28).Perm (levels 52) := by decide +kernel
theorem fc52_g28 : rowOK (gramRow fc52 28 48) 28 48 = true := by decide +kernel
theorem fc52_c29 : (col fc52 29).Perm (levels 52) := by decide +kernel
theorem fc52_g29 : rowOK (gramRow fc52 29 48) 29 48 = true := by decide +kernel

end OLH
