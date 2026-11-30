import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c152 : (col rule256 152).Perm (levels 256) := by decide +kernel
theorem rule256_c153 : (col rule256 153).Perm (levels 256) := by decide +kernel

end OLH
