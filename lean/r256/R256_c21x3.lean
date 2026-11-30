import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c174 : (col rule256 174).Perm (levels 256) := by decide +kernel
theorem rule256_c175 : (col rule256 175).Perm (levels 256) := by decide +kernel

end OLH
