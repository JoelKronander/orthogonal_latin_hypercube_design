import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c202 : (col rule256 202).Perm (levels 256) := by decide +kernel
theorem rule256_c203 : (col rule256 203).Perm (levels 256) := by decide +kernel

end OLH
