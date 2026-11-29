import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c170 : (col rule256 170).Perm (levels 256) := by decide +kernel
theorem rule256_c171 : (col rule256 171).Perm (levels 256) := by decide +kernel

end OLH
