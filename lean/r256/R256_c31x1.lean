import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c250 : (col rule256 250).Perm (levels 256) := by decide +kernel
theorem rule256_c251 : (col rule256 251).Perm (levels 256) := by decide +kernel

end OLH
