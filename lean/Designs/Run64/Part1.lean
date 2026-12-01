import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 5 to 9 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c5 : (col rule64 5).Perm (levels 64) := by decide +kernel
theorem rule64_g5 : rowOK (gramRow rule64 5 60) 5 60 = true := by decide +kernel
theorem rule64_c6 : (col rule64 6).Perm (levels 64) := by decide +kernel
theorem rule64_g6 : rowOK (gramRow rule64 6 60) 6 60 = true := by decide +kernel
theorem rule64_c7 : (col rule64 7).Perm (levels 64) := by decide +kernel
theorem rule64_g7 : rowOK (gramRow rule64 7 60) 7 60 = true := by decide +kernel
theorem rule64_c8 : (col rule64 8).Perm (levels 64) := by decide +kernel
theorem rule64_g8 : rowOK (gramRow rule64 8 60) 8 60 = true := by decide +kernel
theorem rule64_c9 : (col rule64 9).Perm (levels 64) := by decide +kernel
theorem rule64_g9 : rowOK (gramRow rule64 9 60) 9 60 = true := by decide +kernel

end OLH
