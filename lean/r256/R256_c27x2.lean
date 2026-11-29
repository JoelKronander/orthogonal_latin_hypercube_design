import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c220 : (col rule256 220).Perm (levels 256) := by decide +kernel
theorem rule256_c221 : (col rule256 221).Perm (levels 256) := by decide +kernel

end OLH
