import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c218 : (col rule256 218).Perm (levels 256) := by decide +kernel
theorem rule256_c219 : (col rule256 219).Perm (levels 256) := by decide +kernel

end OLH
