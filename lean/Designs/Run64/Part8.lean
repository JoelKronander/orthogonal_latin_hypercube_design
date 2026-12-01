import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 40 to 44 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c40 : (col rule64 40).Perm (levels 64) := by decide +kernel
theorem rule64_g40 : rowOK (gramRow rule64 40 60) 40 60 = true := by decide +kernel
theorem rule64_c41 : (col rule64 41).Perm (levels 64) := by decide +kernel
theorem rule64_g41 : rowOK (gramRow rule64 41 60) 41 60 = true := by decide +kernel
theorem rule64_c42 : (col rule64 42).Perm (levels 64) := by decide +kernel
theorem rule64_g42 : rowOK (gramRow rule64 42 60) 42 60 = true := by decide +kernel
theorem rule64_c43 : (col rule64 43).Perm (levels 64) := by decide +kernel
theorem rule64_g43 : rowOK (gramRow rule64 43 60) 43 60 = true := by decide +kernel
theorem rule64_c44 : (col rule64 44).Perm (levels 64) := by decide +kernel
theorem rule64_g44 : rowOK (gramRow rule64 44 60) 44 60 = true := by decide +kernel

end OLH
