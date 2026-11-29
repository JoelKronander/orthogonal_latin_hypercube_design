import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c210 : (col rule256 210).Perm (levels 256) := by decide +kernel
theorem rule256_c211 : (col rule256 211).Perm (levels 256) := by decide +kernel

end OLH
