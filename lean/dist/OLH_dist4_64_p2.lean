import OLH_dist4_base
import R64_d

namespace OLH
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dist4_64_b32 : ∀ t, t < 16 → rowTwoDist rule64 174720 163800 (32 + t) = true := by decide +kernel

end OLH
