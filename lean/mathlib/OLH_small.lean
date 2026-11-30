import OLH_corollary2
import OLH_law_cases

/-!
# 11 and 12 runs: the largest number of columns is 8 or 9

* `kstar_11_bounds`: a design with 11 runs and 8 columns exists, and no design with 11 runs has
  more than 9 columns (Theorem 2, through `table1_odd_bound`).
* `kstar_12_bounds`: a design with 12 runs and 8 columns exists, and no design with 12 runs has
  more than 9 columns (Theorem 1, through `no_olh_12`).

Whether 9 columns are possible for 11 or for 12 runs is not decided here.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLH

/-- **11 runs.**  `8 ≤ k*(11) ≤ 9`. -/
theorem kstar_11_bounds :
    (∃ D : List (List ℤ), IsOLH 11 8 D) ∧
      ∀ (k : ℕ) (D : List (List ℤ)), IsOLH 11 k D → k ≤ 9 := by
  refine ⟨exists_olh_11_8, fun k D h => ?_⟩
  have hb := OLHTheorem2.table1_odd_bound (i := 3) (by norm_num) h
  have e : OLHTheorem2.table1Odd.getD 3 0 = 9 := by decide
  omega

/-- **12 runs.**  `8 ≤ k*(12) ≤ 9`. -/
theorem kstar_12_bounds :
    (∃ D : List (List ℤ), IsOLH 12 8 D) ∧
      ∀ (k : ℕ) (D : List (List ℤ)), IsOLH 12 k D → k ≤ 9 := by
  refine ⟨exists_olh_12_8, fun k D h => ?_⟩
  by_contra hk
  exact no_olh_12 (exists_fewer (by omega) ⟨D, h⟩)

end OLH
