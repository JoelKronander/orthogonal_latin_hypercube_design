import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 55 to 59 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c55 : (col rule64 55).Perm (levels 64) := by decide +kernel
theorem rule64_g55 : rowOK (gramRow rule64 55 60) 55 60 = true := by decide +kernel
theorem rule64_c56 : (col rule64 56).Perm (levels 64) := by decide +kernel
theorem rule64_g56 : rowOK (gramRow rule64 56 60) 56 60 = true := by decide +kernel
theorem rule64_c57 : (col rule64 57).Perm (levels 64) := by decide +kernel
theorem rule64_g57 : rowOK (gramRow rule64 57 60) 57 60 = true := by decide +kernel
theorem rule64_c58 : (col rule64 58).Perm (levels 64) := by decide +kernel
theorem rule64_g58 : rowOK (gramRow rule64 58 60) 58 60 = true := by decide +kernel
theorem rule64_c59 : (col rule64 59).Perm (levels 64) := by decide +kernel
theorem rule64_g59 : rowOK (gramRow rule64 59 60) 59 60 = true := by decide +kernel

end OLH
