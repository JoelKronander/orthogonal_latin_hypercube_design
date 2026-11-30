import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c194 : (col rule256 194).Perm (levels 256) := by decide +kernel
theorem rule256_c195 : (col rule256 195).Perm (levels 256) := by decide +kernel

end OLH
