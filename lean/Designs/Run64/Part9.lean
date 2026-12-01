import Designs.Run64.Design
import Designs.Run64.Gram

/-! Columns 45 to 49 of the design with 64 runs: the levels, and orthogonality to all other columns. -/

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule64_c45 : (col rule64 45).Perm (levels 64) := by decide +kernel
theorem rule64_g45 : rowOK (gramRow rule64 45 60) 45 60 = true := by decide +kernel
theorem rule64_c46 : (col rule64 46).Perm (levels 64) := by decide +kernel
theorem rule64_g46 : rowOK (gramRow rule64 46 60) 46 60 = true := by decide +kernel
theorem rule64_c47 : (col rule64 47).Perm (levels 64) := by decide +kernel
theorem rule64_g47 : rowOK (gramRow rule64 47 60) 47 60 = true := by decide +kernel
theorem rule64_c48 : (col rule64 48).Perm (levels 64) := by decide +kernel
theorem rule64_g48 : rowOK (gramRow rule64 48 60) 48 60 = true := by decide +kernel
theorem rule64_c49 : (col rule64 49).Perm (levels 64) := by decide +kernel
theorem rule64_g49 : rowOK (gramRow rule64 49 60) 49 60 = true := by decide +kernel

end OLH
