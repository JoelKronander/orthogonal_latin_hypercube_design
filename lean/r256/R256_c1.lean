import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c8 : (col rule256 8).Perm (levels 256) := by decide +kernel
theorem rule256_c9 : (col rule256 9).Perm (levels 256) := by decide +kernel
theorem rule256_c10 : (col rule256 10).Perm (levels 256) := by decide +kernel
theorem rule256_c11 : (col rule256 11).Perm (levels 256) := by decide +kernel
theorem rule256_c12 : (col rule256 12).Perm (levels 256) := by decide +kernel
theorem rule256_c13 : (col rule256 13).Perm (levels 256) := by decide +kernel
theorem rule256_c14 : (col rule256 14).Perm (levels 256) := by decide +kernel
theorem rule256_c15 : (col rule256 15).Perm (levels 256) := by decide +kernel

end OLH
