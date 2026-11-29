import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c178 : (col rule256 178).Perm (levels 256) := by decide +kernel
theorem rule256_c179 : (col rule256 179).Perm (levels 256) := by decide +kernel

end OLH
