import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c176 : (col rule256 176).Perm (levels 256) := by decide +kernel
theorem rule256_c177 : (col rule256 177).Perm (levels 256) := by decide +kernel

end OLH
