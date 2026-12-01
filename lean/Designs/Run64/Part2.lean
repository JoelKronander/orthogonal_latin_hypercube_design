import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 10 to 14 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c10 : (col rule64 10).Perm (levels 64) := by decide +kernel
theorem rule64_g10 : rowOK (gramRow rule64 10 60) 10 60 = true := by decide +kernel
theorem rule64_c11 : (col rule64 11).Perm (levels 64) := by decide +kernel
theorem rule64_g11 : rowOK (gramRow rule64 11 60) 11 60 = true := by decide +kernel
theorem rule64_c12 : (col rule64 12).Perm (levels 64) := by decide +kernel
theorem rule64_g12 : rowOK (gramRow rule64 12 60) 12 60 = true := by decide +kernel
theorem rule64_c13 : (col rule64 13).Perm (levels 64) := by decide +kernel
theorem rule64_g13 : rowOK (gramRow rule64 13 60) 13 60 = true := by decide +kernel
theorem rule64_c14 : (col rule64 14).Perm (levels 64) := by decide +kernel
theorem rule64_g14 : rowOK (gramRow rule64 14 60) 14 60 = true := by decide +kernel

end OLH
