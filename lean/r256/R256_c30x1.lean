import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c242 : (col rule256 242).Perm (levels 256) := by decide +kernel
theorem rule256_c243 : (col rule256 243).Perm (levels 256) := by decide +kernel

end OLH
