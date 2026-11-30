import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c240 : (col rule256 240).Perm (levels 256) := by decide +kernel
theorem rule256_c241 : (col rule256 241).Perm (levels 256) := by decide +kernel

end OLH
