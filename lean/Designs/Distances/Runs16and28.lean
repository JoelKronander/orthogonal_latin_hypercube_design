import Designs.TwoCirculant
import Theorem5.Groups

/-!
# Distances between the runs of the designs with 16 and 28 runs and `n - 2` columns

The designs are `m16`, `m28` of `Designs/TwoCirculant.lean`.  In the integer scaling every two different runs are at
squared distance `2S` or `2S(n - 2)/n`, where `S = n(n² - 1)/3` is the squared length of a
column: 2720 or 2380 for 16 runs, 14616 or 13572 for 28 runs.  Both values occur.
Core Lean only.
-/

namespace OLH

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dist_16 : twoDist m16 2720 2380 = true := by decide +kernel
theorem dist_16_min : sqdist (m16.getD 0 []) (m16.getD 7 []) = 2380 := by decide +kernel
theorem dist_16_max : sqdist (m16.getD 0 []) (m16.getD 1 []) = 2720 := by decide +kernel

theorem dist_28 : twoDist m28 14616 13572 = true := by decide +kernel
theorem dist_28_min : sqdist (m28.getD 0 []) (m28.getD 13 []) = 13572 := by decide +kernel
theorem dist_28_max : sqdist (m28.getD 0 []) (m28.getD 1 []) = 14616 := by decide +kernel

end OLH
