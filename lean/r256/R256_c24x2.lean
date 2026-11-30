import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c196 : (col rule256 196).Perm (levels 256) := by decide +kernel
theorem rule256_c197 : (col rule256 197).Perm (levels 256) := by decide +kernel

end OLH
