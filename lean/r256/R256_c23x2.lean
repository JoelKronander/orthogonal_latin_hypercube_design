import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c188 : (col rule256 188).Perm (levels 256) := by decide +kernel
theorem rule256_c189 : (col rule256 189).Perm (levels 256) := by decide +kernel

end OLH
