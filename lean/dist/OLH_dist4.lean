import OLH_dist4_32_p0
import OLH_dist4_32_p1
import OLH_dist4_40_p0
import OLH_dist4_40_p1
import OLH_dist4_56_p0
import OLH_dist4_56_p1
import OLH_dist4_56_p2
import OLH_dist4_56_p3
import OLH_dist4_64_p0
import OLH_dist4_64_p1
import OLH_dist4_64_p2
import OLH_dist4_64_p3

/-!
Distances between the runs of the designs with `n - 4` columns for 32, 40, 56 and 64 runs
(`fc32`, `fc40`, `fc56` of Section 4.5 and `rule64` of Section 4.3).  In the integer scaling every two
different runs are at squared distance `2S` or `2S(n - 4)/n`, where `S = n(n² - 1)/3` is the squared
length of a column, and both values occur:
21824 or 19096 for 32 runs, 42640 or 38376 for 40, 117040 or 108680 for 56, 174720 or 163800 for 64.
The rows are checked in the part files `OLH_dist4_*_p*.lean`.
Core Lean 4 only; no `sorry`, no `native_decide`.
-/

namespace OLH
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Every two different runs of the design with 32 runs and 28 columns are at squared distance 21824 or 19096. -/
theorem dist_32_28 : ∀ i, i < 32 → rowTwoDist fc32 21824 19096 i = true := by
  intro i hi
  by_cases h0 : i < 16
  · exact block_cover (fun i => rowTwoDist fc32 21824 19096 i = true) 0 16 dist4_32_b0 i (by omega) (by omega)
  by_cases h16 : i < 32
  · exact block_cover (fun i => rowTwoDist fc32 21824 19096 i = true) 16 16 dist4_32_b16 i (by omega) (by omega)
  omega

/-- Both distances occur. -/
theorem dist_32_28_both : (hasDist fc32 21824 && hasDist fc32 19096) = true := by decide +kernel

/-- Every two different runs of the design with 40 runs and 36 columns are at squared distance 42640 or 38376. -/
theorem dist_40_36 : ∀ i, i < 40 → rowTwoDist fc40 42640 38376 i = true := by
  intro i hi
  by_cases h0 : i < 20
  · exact block_cover (fun i => rowTwoDist fc40 42640 38376 i = true) 0 20 dist4_40_b0 i (by omega) (by omega)
  by_cases h20 : i < 40
  · exact block_cover (fun i => rowTwoDist fc40 42640 38376 i = true) 20 20 dist4_40_b20 i (by omega) (by omega)
  omega

/-- Both distances occur. -/
theorem dist_40_36_both : (hasDist fc40 42640 && hasDist fc40 38376) = true := by decide +kernel

/-- Every two different runs of the design with 56 runs and 52 columns are at squared distance 117040 or 108680. -/
theorem dist_56_52 : ∀ i, i < 56 → rowTwoDist fc56 117040 108680 i = true := by
  intro i hi
  by_cases h0 : i < 14
  · exact block_cover (fun i => rowTwoDist fc56 117040 108680 i = true) 0 14 dist4_56_b0 i (by omega) (by omega)
  by_cases h14 : i < 28
  · exact block_cover (fun i => rowTwoDist fc56 117040 108680 i = true) 14 14 dist4_56_b14 i (by omega) (by omega)
  by_cases h28 : i < 42
  · exact block_cover (fun i => rowTwoDist fc56 117040 108680 i = true) 28 14 dist4_56_b28 i (by omega) (by omega)
  by_cases h42 : i < 56
  · exact block_cover (fun i => rowTwoDist fc56 117040 108680 i = true) 42 14 dist4_56_b42 i (by omega) (by omega)
  omega

/-- Both distances occur. -/
theorem dist_56_52_both : (hasDist fc56 117040 && hasDist fc56 108680) = true := by decide +kernel

/-- Every two different runs of the design with 64 runs and 60 columns are at squared distance 174720 or 163800. -/
theorem dist_64_60 : ∀ i, i < 64 → rowTwoDist rule64 174720 163800 i = true := by
  intro i hi
  by_cases h0 : i < 16
  · exact block_cover (fun i => rowTwoDist rule64 174720 163800 i = true) 0 16 dist4_64_b0 i (by omega) (by omega)
  by_cases h16 : i < 32
  · exact block_cover (fun i => rowTwoDist rule64 174720 163800 i = true) 16 16 dist4_64_b16 i (by omega) (by omega)
  by_cases h32 : i < 48
  · exact block_cover (fun i => rowTwoDist rule64 174720 163800 i = true) 32 16 dist4_64_b32 i (by omega) (by omega)
  by_cases h48 : i < 64
  · exact block_cover (fun i => rowTwoDist rule64 174720 163800 i = true) 48 16 dist4_64_b48 i (by omega) (by omega)
  omega

/-- Both distances occur. -/
theorem dist_64_60_both : (hasDist rule64 174720 && hasDist rule64 163800) = true := by decide +kernel

end OLH

#print axioms OLH.dist_32_28
#print axioms OLH.dist_32_28_both
#print axioms OLH.dist_40_36
#print axioms OLH.dist_40_36_both
#print axioms OLH.dist_56_52
#print axioms OLH.dist_56_52_both
#print axioms OLH.dist_64_60
#print axioms OLH.dist_64_60_both
