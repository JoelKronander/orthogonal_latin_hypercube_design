import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c236 : (col rule256 236).Perm (levels 256) := by decide +kernel
theorem rule256_c237 : (col rule256 237).Perm (levels 256) := by decide +kernel

end OLH
