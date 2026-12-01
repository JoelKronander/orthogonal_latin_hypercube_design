import Designs.Distances.Base
import Designs.FourCirculant.Run40

namespace OLH
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dist4_40_b20 : ∀ t, t < 20 → rowTwoDist fc40 42640 38376 (20 + t) = true := by decide +kernel

end OLH
