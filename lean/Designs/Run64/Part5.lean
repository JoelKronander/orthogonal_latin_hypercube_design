import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 25 to 29 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c25 : (col rule64 25).Perm (levels 64) := by decide +kernel
theorem rule64_g25 : rowOK (gramRow rule64 25 60) 25 60 = true := by decide +kernel
theorem rule64_c26 : (col rule64 26).Perm (levels 64) := by decide +kernel
theorem rule64_g26 : rowOK (gramRow rule64 26 60) 26 60 = true := by decide +kernel
theorem rule64_c27 : (col rule64 27).Perm (levels 64) := by decide +kernel
theorem rule64_g27 : rowOK (gramRow rule64 27 60) 27 60 = true := by decide +kernel
theorem rule64_c28 : (col rule64 28).Perm (levels 64) := by decide +kernel
theorem rule64_g28 : rowOK (gramRow rule64 28 60) 28 60 = true := by decide +kernel
theorem rule64_c29 : (col rule64 29).Perm (levels 64) := by decide +kernel
theorem rule64_g29 : rowOK (gramRow rule64 29 60) 29 60 = true := by decide +kernel

end OLH
