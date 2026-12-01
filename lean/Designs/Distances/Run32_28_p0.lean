import Designs.Distances.Base
import Designs.FourCirculant.Run32

namespace OLH
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dist4_32_b0 : ∀ t, t < 16 → rowTwoDist fc32 21824 19096 (0 + t) = true := by decide +kernel

end OLH
