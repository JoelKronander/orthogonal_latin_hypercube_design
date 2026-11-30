import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c180 : (col rule256 180).Perm (levels 256) := by decide +kernel
theorem rule256_c181 : (col rule256 181).Perm (levels 256) := by decide +kernel

end OLH
