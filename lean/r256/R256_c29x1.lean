import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c234 : (col rule256 234).Perm (levels 256) := by decide +kernel
theorem rule256_c235 : (col rule256 235).Perm (levels 256) := by decide +kernel

end OLH
