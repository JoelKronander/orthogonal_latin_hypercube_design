import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c232 : (col rule256 232).Perm (levels 256) := by decide +kernel
theorem rule256_c233 : (col rule256 233).Perm (levels 256) := by decide +kernel

end OLH
