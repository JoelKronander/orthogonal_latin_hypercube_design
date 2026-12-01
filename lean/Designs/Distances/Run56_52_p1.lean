import Designs.Distances.Base
import Designs.FourCirculant.Run56

namespace OLH
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dist4_56_b14 : ∀ t, t < 14 → rowTwoDist fc56 117040 108680 (14 + t) = true := by decide +kernel

end OLH
