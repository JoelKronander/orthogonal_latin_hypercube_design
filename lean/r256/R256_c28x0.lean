import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c224 : (col rule256 224).Perm (levels 256) := by decide +kernel
theorem rule256_c225 : (col rule256 225).Perm (levels 256) := by decide +kernel

end OLH
