import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c158 : (col rule256 158).Perm (levels 256) := by decide +kernel
theorem rule256_c159 : (col rule256 159).Perm (levels 256) := by decide +kernel

end OLH
