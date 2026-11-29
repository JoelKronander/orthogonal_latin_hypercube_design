import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c214 : (col rule256 214).Perm (levels 256) := by decide +kernel
theorem rule256_c215 : (col rule256 215).Perm (levels 256) := by decide +kernel

end OLH
