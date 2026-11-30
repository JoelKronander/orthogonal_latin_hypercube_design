import OLH_dist4_base
import FC56_d

namespace OLH
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dist4_56_b28 : ∀ t, t < 14 → rowTwoDist fc56 117040 108680 (28 + t) = true := by decide +kernel

end OLH
