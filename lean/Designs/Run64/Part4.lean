import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 20 to 24 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c20 : (col rule64 20).Perm (levels 64) := by decide +kernel
theorem rule64_g20 : rowOK (gramRow rule64 20 60) 20 60 = true := by decide +kernel
theorem rule64_c21 : (col rule64 21).Perm (levels 64) := by decide +kernel
theorem rule64_g21 : rowOK (gramRow rule64 21 60) 21 60 = true := by decide +kernel
theorem rule64_c22 : (col rule64 22).Perm (levels 64) := by decide +kernel
theorem rule64_g22 : rowOK (gramRow rule64 22 60) 22 60 = true := by decide +kernel
theorem rule64_c23 : (col rule64 23).Perm (levels 64) := by decide +kernel
theorem rule64_g23 : rowOK (gramRow rule64 23 60) 23 60 = true := by decide +kernel
theorem rule64_c24 : (col rule64 24).Perm (levels 64) := by decide +kernel
theorem rule64_g24 : rowOK (gramRow rule64 24 60) 24 60 = true := by decide +kernel

end OLH
