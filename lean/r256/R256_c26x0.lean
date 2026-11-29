import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c208 : (col rule256 208).Perm (levels 256) := by decide +kernel
theorem rule256_c209 : (col rule256 209).Perm (levels 256) := by decide +kernel

end OLH
