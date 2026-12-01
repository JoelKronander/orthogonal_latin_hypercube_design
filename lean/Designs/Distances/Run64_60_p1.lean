import Designs.Distances.Base
import Designs.Run64.Design

namespace OLH
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dist4_64_b16 : ∀ t, t < 16 → rowTwoDist rule64 174720 163800 (16 + t) = true := by decide +kernel

end OLH
