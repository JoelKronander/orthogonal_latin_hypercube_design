import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c246 : (col rule256 246).Perm (levels 256) := by decide +kernel
theorem rule256_c247 : (col rule256 247).Perm (levels 256) := by decide +kernel

end OLH
