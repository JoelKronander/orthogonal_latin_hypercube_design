import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c228 : (col rule256 228).Perm (levels 256) := by decide +kernel
theorem rule256_c229 : (col rule256 229).Perm (levels 256) := by decide +kernel

end OLH
