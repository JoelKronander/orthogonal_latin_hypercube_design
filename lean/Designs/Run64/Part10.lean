import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 50 to 54 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c50 : (col rule64 50).Perm (levels 64) := by decide +kernel
theorem rule64_g50 : rowOK (gramRow rule64 50 60) 50 60 = true := by decide +kernel
theorem rule64_c51 : (col rule64 51).Perm (levels 64) := by decide +kernel
theorem rule64_g51 : rowOK (gramRow rule64 51 60) 51 60 = true := by decide +kernel
theorem rule64_c52 : (col rule64 52).Perm (levels 64) := by decide +kernel
theorem rule64_g52 : rowOK (gramRow rule64 52 60) 52 60 = true := by decide +kernel
theorem rule64_c53 : (col rule64 53).Perm (levels 64) := by decide +kernel
theorem rule64_g53 : rowOK (gramRow rule64 53 60) 53 60 = true := by decide +kernel
theorem rule64_c54 : (col rule64 54).Perm (levels 64) := by decide +kernel
theorem rule64_g54 : rowOK (gramRow rule64 54 60) 54 60 = true := by decide +kernel

end OLH
