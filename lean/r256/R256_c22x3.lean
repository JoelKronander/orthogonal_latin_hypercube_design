import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c182 : (col rule256 182).Perm (levels 256) := by decide +kernel
theorem rule256_c183 : (col rule256 183).Perm (levels 256) := by decide +kernel

end OLH
