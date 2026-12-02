import Theorem1.MultiplesOfFour
import Theorem1.OddRunSizes

/-!
# 11, 12 and 13 runs

* `d11`, `exists_olh_11_8`: the design with 11 runs and 8 columns of the repository, here in the integer
  scaling (the file `designs/olh11_8.txt` has it in centred levels).  `d12`, `d13`: designs with 8
  columns for 12 and 13 runs; `d12` is the file `designs/olh12_8.txt`.
* `kstar_11_bounds`, `kstar_12_bounds`: with the upper bounds of Theorem 1, `k*(11)` and `k*(12)` are
  each 8 or 9.
-/

namespace OLH

def d11 : List (List Int) := [
  [-10, -6, -10, 6, 2, 2, 2, 10],
  [-8, -2, 10, -6, -4, -4, 8, 0],
  [-6, 8, -2, -2, -6, 8, -8, -8],
  [-4, 10, 6, -4, 6, -2, -2, 8],
  [-2, 6, -6, 8, 4, -6, 4, -10],
  [0, -10, 4, 0, 0, 10, -6, -2],
  [2, -8, -4, -10, 8, -8, -4, -6],
  [4, -4, 8, 10, -2, 0, 6, -4],
  [6, 0, 0, 4, -10, -10, -10, 6],
  [8, 2, -8, -8, -8, 4, 10, 2],
  [10, 4, 2, 2, 10, 6, 0, 4]
]

def d12 : List (List Int) := [
  [-11, -9, 9, 1, -11, 5, 1, -3],
  [-9, 11, -11, -3, 3, 1, 7, -1],
  [-7, 1, 5, 5, 9, -5, -11, 11],
  [-5, 5, 1, -5, -7, 7, 3, 5],
  [-3, -11, -3, -1, 11, -3, 11, 3],
  [-1, -7, -9, 9, -3, -7, -5, -11],
  [1, 3, 7, -9, 5, -1, -9, -5],
  [3, 7, -7, 7, -5, 3, -7, 1],
  [5, 9, 11, 3, -1, -11, 9, -7],
  [7, -3, -1, -7, 7, 11, -3, -9],
  [9, -5, -5, -11, -9, -9, -1, 9],
  [11, -1, 3, 11, 1, 9, 5, 7]
]

def d13 : List (List Int) := [
  [-12, 12, -4, -4, -4, 12, 4, 8],
  [-10, -4, 4, -10, 12, 0, 8, -8],
  [-8, 0, 12, 10, -2, -6, 0, 4],
  [-6, 2, -2, 8, -8, -12, 2, -10],
  [-4, -12, -10, -8, 2, -8, -10, 12],
  [-2, 4, -8, 6, 4, 10, -8, -6],
  [0, -8, 2, 12, 10, 4, -4, 0],
  [2, -10, 0, -6, -12, 2, 12, -2],
  [4, 8, 8, -2, -6, -4, -6, 10],
  [6, 6, 6, -12, 0, -2, -12, -12],
  [8, -6, -6, 4, -10, 8, -2, -4],
  [10, 10, -12, 2, 8, -10, 10, 2],
  [12, -2, 10, 0, 6, 6, 6, 6]
]

/-- An orthogonal Latin hypercube with 11 runs and 8 columns exists. -/
theorem exists_olh_11_8 : ∃ D : List (List Int), IsOLH 11 8 D :=
  ⟨d11, by unfold IsOLH; decide +kernel⟩

/-- An orthogonal Latin hypercube with 12 runs and 8 columns exists. -/
theorem exists_olh_12_8 : ∃ D : List (List Int), IsOLH 12 8 D :=
  ⟨d12, by unfold IsOLH; decide +kernel⟩

/-- An orthogonal Latin hypercube with 13 runs and 8 columns exists. -/
theorem exists_olh_13_8 : ∃ D : List (List Int), IsOLH 13 8 D :=
  ⟨d13, by unfold IsOLH; decide +kernel⟩

/-- **11 runs.**  `8 ≤ k*(11) ≤ 9`. -/
theorem kstar_11_bounds :
    (∃ D : List (List ℤ), IsOLH 11 8 D) ∧
      ∀ (k : ℕ) (D : List (List ℤ)), IsOLH 11 k D → k ≤ 9 := by
  refine ⟨exists_olh_11_8, fun k D h => ?_⟩
  have hb := OLHForms.odd_bound_upto_61 (i := 3) (by norm_num) h
  have e : OLHForms.oddBounds.getD 3 0 = 9 := by decide
  omega

/-- **12 runs.**  `8 ≤ k*(12) ≤ 9`. -/
theorem kstar_12_bounds :
    (∃ D : List (List ℤ), IsOLH 12 8 D) ∧
      ∀ (k : ℕ) (D : List (List ℤ)), IsOLH 12 k D → k ≤ 9 := by
  refine ⟨exists_olh_12_8, fun k D h => ?_⟩
  by_contra hk
  obtain ⟨D', h'⟩ := exists_fewer (j := 10) (by omega) ⟨D, h⟩
  exact OLHForms.no_olh_zero_or_eight_mod_twelve (n := 12) (by norm_num) (Or.inl (by norm_num)) D' h'

end OLH
