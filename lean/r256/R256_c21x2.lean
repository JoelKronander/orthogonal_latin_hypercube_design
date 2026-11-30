import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c172 : (col rule256 172).Perm (levels 256) := by decide +kernel
theorem rule256_c173 : (col rule256 173).Perm (levels 256) := by decide +kernel

end OLH
