import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 15 to 19 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c15 : (col rule64 15).Perm (levels 64) := by decide +kernel
theorem rule64_g15 : rowOK (gramRow rule64 15 60) 15 60 = true := by decide +kernel
theorem rule64_c16 : (col rule64 16).Perm (levels 64) := by decide +kernel
theorem rule64_g16 : rowOK (gramRow rule64 16 60) 16 60 = true := by decide +kernel
theorem rule64_c17 : (col rule64 17).Perm (levels 64) := by decide +kernel
theorem rule64_g17 : rowOK (gramRow rule64 17 60) 17 60 = true := by decide +kernel
theorem rule64_c18 : (col rule64 18).Perm (levels 64) := by decide +kernel
theorem rule64_g18 : rowOK (gramRow rule64 18 60) 18 60 = true := by decide +kernel
theorem rule64_c19 : (col rule64 19).Perm (levels 64) := by decide +kernel
theorem rule64_g19 : rowOK (gramRow rule64 19 60) 19 60 = true := by decide +kernel

end OLH
