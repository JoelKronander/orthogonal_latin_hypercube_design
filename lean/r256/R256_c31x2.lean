import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c252 : (col rule256 252).Perm (levels 256) := by decide +kernel
theorem rule256_c253 : (col rule256 253).Perm (levels 256) := by decide +kernel

end OLH
