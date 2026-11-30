import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c226 : (col rule256 226).Perm (levels 256) := by decide +kernel
theorem rule256_c227 : (col rule256 227).Perm (levels 256) := by decide +kernel

end OLH
