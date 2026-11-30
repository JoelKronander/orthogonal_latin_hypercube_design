import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c198 : (col rule256 198).Perm (levels 256) := by decide +kernel
theorem rule256_c199 : (col rule256 199).Perm (levels 256) := by decide +kernel

end OLH
