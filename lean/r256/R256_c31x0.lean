import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c248 : (col rule256 248).Perm (levels 256) := by decide +kernel
theorem rule256_c249 : (col rule256 249).Perm (levels 256) := by decide +kernel

end OLH
