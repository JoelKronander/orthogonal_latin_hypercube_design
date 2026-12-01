import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 30 to 34 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c30 : (col rule64 30).Perm (levels 64) := by decide +kernel
theorem rule64_g30 : rowOK (gramRow rule64 30 60) 30 60 = true := by decide +kernel
theorem rule64_c31 : (col rule64 31).Perm (levels 64) := by decide +kernel
theorem rule64_g31 : rowOK (gramRow rule64 31 60) 31 60 = true := by decide +kernel
theorem rule64_c32 : (col rule64 32).Perm (levels 64) := by decide +kernel
theorem rule64_g32 : rowOK (gramRow rule64 32 60) 32 60 = true := by decide +kernel
theorem rule64_c33 : (col rule64 33).Perm (levels 64) := by decide +kernel
theorem rule64_g33 : rowOK (gramRow rule64 33 60) 33 60 = true := by decide +kernel
theorem rule64_c34 : (col rule64 34).Perm (levels 64) := by decide +kernel
theorem rule64_g34 : rowOK (gramRow rule64 34 60) 34 60 = true := by decide +kernel

end OLH
