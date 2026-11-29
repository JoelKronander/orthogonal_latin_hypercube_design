import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c184 : (col rule256 184).Perm (levels 256) := by decide +kernel
theorem rule256_c185 : (col rule256 185).Perm (levels 256) := by decide +kernel

end OLH
