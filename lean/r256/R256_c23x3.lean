import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c190 : (col rule256 190).Perm (levels 256) := by decide +kernel
theorem rule256_c191 : (col rule256 191).Perm (levels 256) := by decide +kernel

end OLH
