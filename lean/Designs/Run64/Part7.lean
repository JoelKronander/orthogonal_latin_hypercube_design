import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 35 to 39 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c35 : (col rule64 35).Perm (levels 64) := by decide +kernel
theorem rule64_g35 : rowOK (gramRow rule64 35 60) 35 60 = true := by decide +kernel
theorem rule64_c36 : (col rule64 36).Perm (levels 64) := by decide +kernel
theorem rule64_g36 : rowOK (gramRow rule64 36 60) 36 60 = true := by decide +kernel
theorem rule64_c37 : (col rule64 37).Perm (levels 64) := by decide +kernel
theorem rule64_g37 : rowOK (gramRow rule64 37 60) 37 60 = true := by decide +kernel
theorem rule64_c38 : (col rule64 38).Perm (levels 64) := by decide +kernel
theorem rule64_g38 : rowOK (gramRow rule64 38 60) 38 60 = true := by decide +kernel
theorem rule64_c39 : (col rule64 39).Perm (levels 64) := by decide +kernel
theorem rule64_g39 : rowOK (gramRow rule64 39 60) 39 60 = true := by decide +kernel

end OLH
