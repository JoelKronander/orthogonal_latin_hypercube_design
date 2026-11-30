import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c212 : (col rule256 212).Perm (levels 256) := by decide +kernel
theorem rule256_c213 : (col rule256 213).Perm (levels 256) := by decide +kernel

end OLH
