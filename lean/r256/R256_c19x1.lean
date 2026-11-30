import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c154 : (col rule256 154).Perm (levels 256) := by decide +kernel
theorem rule256_c155 : (col rule256 155).Perm (levels 256) := by decide +kernel

end OLH
