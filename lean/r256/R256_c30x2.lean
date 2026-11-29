import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c244 : (col rule256 244).Perm (levels 256) := by decide +kernel
theorem rule256_c245 : (col rule256 245).Perm (levels 256) := by decide +kernel

end OLH
