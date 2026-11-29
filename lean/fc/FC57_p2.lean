import FC57_d

/-! Columns 20–29 of the 57-run design: Latin property and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem fc57_c20 : (col fc57 20).Perm (levels 57) := by decide +kernel
theorem fc57_g20 : rowOK (gramRow fc57 20 52) 20 52 = true := by decide +kernel
theorem fc57_c21 : (col fc57 21).Perm (levels 57) := by decide +kernel
theorem fc57_g21 : rowOK (gramRow fc57 21 52) 21 52 = true := by decide +kernel
theorem fc57_c22 : (col fc57 22).Perm (levels 57) := by decide +kernel
theorem fc57_g22 : rowOK (gramRow fc57 22 52) 22 52 = true := by decide +kernel
theorem fc57_c23 : (col fc57 23).Perm (levels 57) := by decide +kernel
theorem fc57_g23 : rowOK (gramRow fc57 23 52) 23 52 = true := by decide +kernel
theorem fc57_c24 : (col fc57 24).Perm (levels 57) := by decide +kernel
theorem fc57_g24 : rowOK (gramRow fc57 24 52) 24 52 = true := by decide +kernel
theorem fc57_c25 : (col fc57 25).Perm (levels 57) := by decide +kernel
theorem fc57_g25 : rowOK (gramRow fc57 25 52) 25 52 = true := by decide +kernel
theorem fc57_c26 : (col fc57 26).Perm (levels 57) := by decide +kernel
theorem fc57_g26 : rowOK (gramRow fc57 26 52) 26 52 = true := by decide +kernel
theorem fc57_c27 : (col fc57 27).Perm (levels 57) := by decide +kernel
theorem fc57_g27 : rowOK (gramRow fc57 27 52) 27 52 = true := by decide +kernel
theorem fc57_c28 : (col fc57 28).Perm (levels 57) := by decide +kernel
theorem fc57_g28 : rowOK (gramRow fc57 28 52) 28 52 = true := by decide +kernel
theorem fc57_c29 : (col fc57 29).Perm (levels 57) := by decide +kernel
theorem fc57_g29 : rowOK (gramRow fc57 29 52) 29 52 = true := by decide +kernel

end OLH
