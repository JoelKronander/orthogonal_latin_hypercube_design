import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c156 : (col rule256 156).Perm (levels 256) := by decide +kernel
theorem rule256_c157 : (col rule256 157).Perm (levels 256) := by decide +kernel

end OLH
