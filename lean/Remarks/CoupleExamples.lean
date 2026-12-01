import Designs.Small
import Remarks.Couple
import Theorem2.Examples1
import Theorem2.Examples2

/-!
# The coupling with the designs of the paper as base

`exists_couple_primePow` of `Remarks/Couple.lean` applied to the designs with 11, 17, 19, 23, 25, 27
and 29 runs: orthogonal Latin hypercubes with `q²` runs and `p (q + 1)` columns.
-/

namespace OLHCouple

open OLH

theorem pp (q p k : ℕ) (hp : p.Prime) (hk : 0 < k) (e : p ^ k = q) : IsPrimePow q :=
  (isPrimePow_nat_iff q).mpr ⟨p, k, hp, hk, e⟩

/-- 121 runs, 96 columns. -/
theorem exists_olh_121_96 : ∃ D : List (List ℤ), IsOLH 121 96 D := by
  have h := exists_couple_primePow (pp 11 11 1 (by decide) (by decide) (by decide))
    exists_olh_11_8
  simpa using h

/-- 289 runs, 216 columns. -/
theorem exists_olh_289_216 : ∃ D : List (List ℤ), IsOLH 289 216 D := by
  have h := exists_couple_primePow (pp 17 17 1 (by decide) (by decide) (by decide))
    ⟨fc17, OLHCirc.olh_17_12_four_circulant⟩
  simpa using h

/-- 361 runs, 280 columns. -/
theorem exists_olh_361_280 : ∃ D : List (List ℤ), IsOLH 361 280 D := by
  have h := exists_couple_primePow (pp 19 19 1 (by decide) (by decide) (by decide))
    ⟨m19, OLHCirc.m19_two_circulant⟩
  simpa using h

/-- 529 runs, 432 columns. -/
theorem exists_olh_529_432 : ∃ D : List (List ℤ), IsOLH 529 432 D := by
  have h := exists_couple_primePow (pp 23 23 1 (by decide) (by decide) (by decide))
    ⟨m23, OLHCirc.m23_two_circulant⟩
  simpa using h

/-- 625 runs, 468 columns. -/
theorem exists_olh_625_468 : ∃ D : List (List ℤ), IsOLH 625 468 D := by
  have h := exists_couple_primePow (pp 25 5 2 (by decide) (by decide) (by decide))
    ⟨m25, OLHCirc.m25_two_circulant⟩
  simpa using h

/-- 729 runs, 616 columns. -/
theorem exists_olh_729_616 : ∃ D : List (List ℤ), IsOLH 729 616 D := by
  have h := exists_couple_primePow (pp 27 3 3 (by decide) (by decide) (by decide))
    ⟨m27, OLHCirc.m27_two_circulant⟩
  simpa using h

/-- 841 runs, 780 columns. -/
theorem exists_olh_841_780 : ∃ D : List (List ℤ), IsOLH 841 780 D := by
  have h := exists_couple_primePow (pp 29 29 1 (by decide) (by decide) (by decide))
    ⟨m29, OLHCirc.m29_two_circulant⟩
  simpa using h

end OLHCouple
