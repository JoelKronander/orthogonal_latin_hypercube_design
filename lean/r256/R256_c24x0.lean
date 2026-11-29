import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c192 : (col rule256 192).Perm (levels 256) := by decide +kernel
theorem rule256_c193 : (col rule256 193).Perm (levels 256) := by decide +kernel

end OLH
