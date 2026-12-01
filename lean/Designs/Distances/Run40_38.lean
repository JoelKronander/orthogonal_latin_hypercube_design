import Designs.TwoCirculant40

/-!
# Distances between the runs of the design with 40 runs and 38 columns

The design is `m40` of `Designs/TwoCirculant40.lean`: every two different runs are at squared distance 42640 = 2S or 40508 = 2S(n - 2)/n in the
integer scaling, with S = n(n² - 1)/3 = 21320.  Core Lean only.
-/

namespace OLH

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def sqdist40 (r s : List Int) : Int :=
  dot (List.zipWith (fun x y => x - y) r s) (List.zipWith (fun x y => x - y) r s)

def twoDist40 (rows : List (List Int)) (d1 d2 : Int) : Bool :=
  (List.range rows.length).all fun i =>
    (List.range rows.length).all fun j =>
      i == j || (sqdist40 (rows.getD i []) (rows.getD j []) == d1
                 || sqdist40 (rows.getD i []) (rows.getD j []) == d2)

theorem dist_40 : twoDist40 m40 42640 40508 = true := by decide +kernel
theorem dist_40_min : sqdist40 (m40.getD 0 []) (m40.getD 19 []) = 40508 := by decide +kernel
theorem dist_40_max : sqdist40 (m40.getD 0 []) (m40.getD 1 []) = 42640 := by decide +kernel

end OLH
