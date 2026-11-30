import R256_d

namespace OLH

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rule256_c32 : (col rule256 32).Perm (levels 256) := by decide +kernel
theorem rule256_c33 : (col rule256 33).Perm (levels 256) := by decide +kernel
theorem rule256_c34 : (col rule256 34).Perm (levels 256) := by decide +kernel
theorem rule256_c35 : (col rule256 35).Perm (levels 256) := by decide +kernel
theorem rule256_c36 : (col rule256 36).Perm (levels 256) := by decide +kernel
theorem rule256_c37 : (col rule256 37).Perm (levels 256) := by decide +kernel
theorem rule256_c38 : (col rule256 38).Perm (levels 256) := by decide +kernel
theorem rule256_c39 : (col rule256 39).Perm (levels 256) := by decide +kernel

end OLH
