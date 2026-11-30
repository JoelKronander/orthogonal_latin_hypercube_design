import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c216 : (col rule256 216).Perm (levels 256) := by decide +kernel
theorem rule256_c217 : (col rule256 217).Perm (levels 256) := by decide +kernel

end OLH
