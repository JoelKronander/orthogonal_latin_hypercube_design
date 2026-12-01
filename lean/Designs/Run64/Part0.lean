import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 0 to 4 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c0 : (col rule64 0).Perm (levels 64) := by decide +kernel
theorem rule64_g0 : rowOK (gramRow rule64 0 60) 0 60 = true := by decide +kernel
theorem rule64_c1 : (col rule64 1).Perm (levels 64) := by decide +kernel
theorem rule64_g1 : rowOK (gramRow rule64 1 60) 1 60 = true := by decide +kernel
theorem rule64_c2 : (col rule64 2).Perm (levels 64) := by decide +kernel
theorem rule64_g2 : rowOK (gramRow rule64 2 60) 2 60 = true := by decide +kernel
theorem rule64_c3 : (col rule64 3).Perm (levels 64) := by decide +kernel
theorem rule64_g3 : rowOK (gramRow rule64 3 60) 3 60 = true := by decide +kernel
theorem rule64_c4 : (col rule64 4).Perm (levels 64) := by decide +kernel
theorem rule64_g4 : rowOK (gramRow rule64 4 60) 4 60 = true := by decide +kernel

end OLH
