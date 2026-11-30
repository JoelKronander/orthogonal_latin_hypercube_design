import Mathlib.Tactic.NormNum
import OLH_maximin
import R256
import R256_groups

/-!
Distances between the runs of the design with 256 runs and 254 columns (`rule256`, Theorem 4).
Every two runs are at squared distance `2S = 11184640` or `2S(n - 2)/n = 11097260`, and both occur.
From `two_distances_olh`, the design (`olh_256_254` in `r256/R256.lean`) and its two classes
(`rule256_groups` in `r256/R256_groups.lean`).  Compiled by `run_256.sh` after `../build.sh all`.
-/

namespace OLHDist

theorem dist_256_254 : ∀ i j, i < 256 → j < 256 → i ≠ j →
    OLH.sqdist (OLH.rule256.getD i []) (OLH.rule256.getD j []) = 11184640 ∨
    OLH.sqdist (OLH.rule256.getD i []) (OLH.rule256.getD j []) = 11097260 := by
  intro i j hi hj hij
  have h := two_distances_olh 256 254 2 128 OLH.rule256 OLH.lab256 OLH.olh_256_254 (by norm_num)
    (by norm_num) OLH.rule256_groups i j hi hj hij
  by_cases hl : OLH.lab256.getD i 0 = OLH.lab256.getD j 0
  · left
    have := h.1 hl
    norm_num at this
    omega
  · right
    have := h.2 hl
    norm_num at this
    omega

theorem dist_256_254_both :
    OLH.sqdist (OLH.rule256.getD 0 []) (OLH.rule256.getD 1 []) = 11184640 ∧
    OLH.sqdist (OLH.rule256.getD 0 []) (OLH.rule256.getD 128 []) = 11097260 := by
  have h1 := (two_distances_olh 256 254 2 128 OLH.rule256 OLH.lab256 OLH.olh_256_254 (by norm_num)
    (by norm_num) OLH.rule256_groups 0 1 (by norm_num) (by norm_num) (by norm_num)).1 (by decide)
  have h2 := (two_distances_olh 256 254 2 128 OLH.rule256 OLH.lab256 OLH.olh_256_254 (by norm_num)
    (by norm_num) OLH.rule256_groups 0 128 (by norm_num) (by norm_num) (by norm_num)).2 (by decide)
  have e1 : (2 : ℤ) * ((256 : ℕ) : ℤ) * (((256 : ℕ) : ℤ) ^ 2 - 1) = 3 * 11184640 := by norm_num
  have e2 : (2 : ℤ) * ((254 : ℕ) : ℤ) * (((256 : ℕ) : ℤ) ^ 2 - 1) = 3 * 11097260 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨mul_left_cancel₀ (by norm_num) h1, mul_left_cancel₀ (by norm_num) h2⟩

end OLHDist

#check @OLHDist.dist_256_254
#print axioms OLHDist.dist_256_254
#check @OLHDist.dist_256_254_both
#print axioms OLHDist.dist_256_254_both
