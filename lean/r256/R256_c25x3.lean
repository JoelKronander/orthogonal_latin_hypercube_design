import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c206 : (col rule256 206).Perm (levels 256) := by decide +kernel
theorem rule256_c207 : (col rule256 207).Perm (levels 256) := by decide +kernel

end OLH
