import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c16 : (col rule256 16).Perm (levels 256) := by decide +kernel
theorem rule256_c17 : (col rule256 17).Perm (levels 256) := by decide +kernel
theorem rule256_c18 : (col rule256 18).Perm (levels 256) := by decide +kernel
theorem rule256_c19 : (col rule256 19).Perm (levels 256) := by decide +kernel
theorem rule256_c20 : (col rule256 20).Perm (levels 256) := by decide +kernel
theorem rule256_c21 : (col rule256 21).Perm (levels 256) := by decide +kernel
theorem rule256_c22 : (col rule256 22).Perm (levels 256) := by decide +kernel
theorem rule256_c23 : (col rule256 23).Perm (levels 256) := by decide +kernel

end OLH
