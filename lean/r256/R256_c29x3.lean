import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c238 : (col rule256 238).Perm (levels 256) := by decide +kernel
theorem rule256_c239 : (col rule256 239).Perm (levels 256) := by decide +kernel

end OLH
