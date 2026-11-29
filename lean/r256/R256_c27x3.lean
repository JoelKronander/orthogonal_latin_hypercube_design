import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c222 : (col rule256 222).Perm (levels 256) := by decide +kernel
theorem rule256_c223 : (col rule256 223).Perm (levels 256) := by decide +kernel

end OLH
