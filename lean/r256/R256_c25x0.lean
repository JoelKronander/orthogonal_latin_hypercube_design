import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c200 : (col rule256 200).Perm (levels 256) := by decide +kernel
theorem rule256_c201 : (col rule256 201).Perm (levels 256) := by decide +kernel

end OLH
