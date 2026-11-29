import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c230 : (col rule256 230).Perm (levels 256) := by decide +kernel
theorem rule256_c231 : (col rule256 231).Perm (levels 256) := by decide +kernel

end OLH
