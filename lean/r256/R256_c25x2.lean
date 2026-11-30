import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c204 : (col rule256 204).Perm (levels 256) := by decide +kernel
theorem rule256_c205 : (col rule256 205).Perm (levels 256) := by decide +kernel

end OLH
