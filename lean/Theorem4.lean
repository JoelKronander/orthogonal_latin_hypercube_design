import Theorem4.Shadow
import Theorem4.Converse

/-!
# Theorem 4 (distances between runs)

**Theorem 4.** Let `D` be an OLH(n, k) with `k ≤ n − 2`.  The smallest squared distance between two
runs of `D` is at most `2kS/n`, where `S = n(n² − 1)/3` is the squared length of a column.  Equality
holds exactly when the runs split into `n − k` parts of `n/(n − k)` runs each on which every column
sums to zero.  In that case two runs of the same part are at squared distance `2S`, and two runs of
different parts are at squared distance `2kS/n`.

Distances are written without fractions: `3 d ≤ 2k(n² − 1)` is `d ≤ 2kS/n`, and `3 d = 2n(n² − 1)` is
`d = 2S`.  The proof is that of the paper (Section 5), written with the inner products of the runs
`b_ij = S(δ_ij − R_ij)` and their squared distances `t_ij = 2S(1 − L_ij)` in place of `R_ij` and `L_ij`.
The files are in `Theorem4/`.

The two statements that the paper mentions after the proof, without printing their proofs, are in
`FurtherDistances.lean`.
-/

namespace OLH

open OLHDist Finset

/-- **Theorem 4, the bound.**  In an OLH(n, k) with `k ≤ n − 2`, two runs are at squared distance at
most `2kS/n`. -/
theorem theorem4_bound (n k : ℕ) (rows : List (List ℤ)) (h : IsOLH n k rows) (hk : k + 2 ≤ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * sqdist (rows.getD i []) (rows.getD j []) ≤ 2 * k * ((n : ℤ) ^ 2 - 1) :=
  maximin_bound n k rows h hk

/-- **Theorem 4, the parts give the distances.**  `GroupsOK rows lab n k g s` says that the labels
`lab` split the runs into `g` parts of `s` runs on which every column sums to zero.  With
`g = n − k` parts, two runs of the same part are at squared distance `2S` and two runs of different
parts at `2kS/n`. -/
theorem theorem4_classes (n k g s : ℕ) (rows : List (List ℤ)) (lab : List ℕ)
    (h : IsOLH n k rows) (hsg : s * g = n) (hkg : k + g = n) (hc : GroupsOK rows lab n k g s) :
    ∀ i j, i < n → j < n → i ≠ j →
      (lab.getD i 0 = lab.getD j 0 →
        3 * sqdist (rows.getD i []) (rows.getD j []) = 2 * n * ((n : ℤ) ^ 2 - 1)) ∧
      (lab.getD i 0 ≠ lab.getD j 0 →
        3 * sqdist (rows.getD i []) (rows.getD j []) = 2 * k * ((n : ℤ) ^ 2 - 1)) :=
  two_distances_olh n k g s rows lab h hsg hkg hc

open Classical in
/-- **Theorem 4, equality.**  Suppose that no two runs are at squared distance less than `2kS/n`.
Call two runs of the same part when they are equal or at squared distance `2S` (`SameClass`).  Then
two runs of different parts are at squared distance `2kS/n`, being of the same part is transitive,
every part has `n/(n − k)` runs, and every column sums to zero on every part. -/
theorem theorem4_equality {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows)
    (hn2 : 2 ≤ n) (hk : k < n)
    (hfar : ∀ i j, i < n → j < n → i ≠ j →
      2 * k * ((n : ℤ) ^ 2 - 1) ≤ 3 * sqdist (rows.getD i []) (rows.getD j [])) :
    (∀ i j, i < n → j < n → ¬ SameClass n rows i j →
      3 * sqdist (rows.getD i []) (rows.getD j []) = 2 * k * ((n : ℤ) ^ 2 - 1)) ∧
    (∀ i j l, i < n → j < n → l < n →
      SameClass n rows i j → SameClass n rows j l → SameClass n rows i l) ∧
    (∀ i, i < n → (n - k) * ((range n).filter (fun j => SameClass n rows i j)).card = n) ∧
    (∀ i l, i < n → l < k →
      ∑ j ∈ (range n).filter (fun j => SameClass n rows i j), ent rows j l = 0) :=
  attains_converse h hn2 hk hfar

end OLH
