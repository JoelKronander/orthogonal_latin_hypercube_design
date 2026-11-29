import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c186 : (col rule256 186).Perm (levels 256) := by decide +kernel
theorem rule256_c187 : (col rule256 187).Perm (levels 256) := by decide +kernel

end OLH
