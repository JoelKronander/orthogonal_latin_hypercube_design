import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c168 : (col rule256 168).Perm (levels 256) := by decide +kernel
theorem rule256_c169 : (col rule256 169).Perm (levels 256) := by decide +kernel

end OLH
