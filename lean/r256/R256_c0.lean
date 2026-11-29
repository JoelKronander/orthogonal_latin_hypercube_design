import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c0 : (col rule256 0).Perm (levels 256) := by decide +kernel
theorem rule256_c1 : (col rule256 1).Perm (levels 256) := by decide +kernel
theorem rule256_c2 : (col rule256 2).Perm (levels 256) := by decide +kernel
theorem rule256_c3 : (col rule256 3).Perm (levels 256) := by decide +kernel
theorem rule256_c4 : (col rule256 4).Perm (levels 256) := by decide +kernel
theorem rule256_c5 : (col rule256 5).Perm (levels 256) := by decide +kernel
theorem rule256_c6 : (col rule256 6).Perm (levels 256) := by decide +kernel
theorem rule256_c7 : (col rule256 7).Perm (levels 256) := by decide +kernel

end OLH
