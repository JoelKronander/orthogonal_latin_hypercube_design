import Theorem5.Shadow
import Theorem5.Converse

/-!
# Theorem 5 (distances between runs) and Corollary 1

**Theorem 5.** Let `D` be an OLH(n, k) with `k ≤ n − 2`.  The smallest squared distance between two
runs of `D` is at most `2kS/n`, where `S = n(n² − 1)/3` is the squared length of a column.  Equality
holds exactly when the runs split into `n − k` classes of `n/(n − k)` runs each on which every column
sums to zero.  In that case two runs of the same class are at squared distance `2S`, and two runs of
different classes are at squared distance `2kS/n`.

**Corollary 1.** Let `n` be even and `1 ≤ k ≤ n − 2`.  If `2(n − k)` does not divide `n`, then every
OLH(n, k) has two runs at squared distance less than `2kS/n`.

Distances are written without fractions: `3 d ≤ 2k(n² − 1)` is `d ≤ 2kS/n`, and `3 d = 2n(n² − 1)` is
`d = 2S`.  The formal proof is a direct computation with the inner products of the runs (the paper
proves the bound with Jung's theorem).  The files are in `Theorem5/`.
-/

namespace OLH

open OLHDist Finset

/-- **Theorem 5, the bound.**  In an OLH(n, k) with `k ≤ n − 2`, two runs are at squared distance at
most `2kS/n`. -/
theorem theorem5_bound (n k : ℕ) (rows : List (List ℤ)) (h : IsOLH n k rows) (hk : k + 2 ≤ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * sqdist (rows.getD i []) (rows.getD j []) ≤ 2 * k * ((n : ℤ) ^ 2 - 1) :=
  maximin_bound n k rows h hk

/-- **Theorem 5, the classes give the distances.**  `GroupsOK rows lab n k g s` says that the labels
`lab` split the runs into `g` classes of `s` runs on which every column sums to zero.  With
`g = n − k` classes, two runs of the same class are at squared distance `2S` and two runs of different
classes at `2kS/n`. -/
theorem theorem5_classes (n k g s : ℕ) (rows : List (List ℤ)) (lab : List ℕ)
    (h : IsOLH n k rows) (hsg : s * g = n) (hkg : k + g = n) (hc : GroupsOK rows lab n k g s) :
    ∀ i j, i < n → j < n → i ≠ j →
      (lab.getD i 0 = lab.getD j 0 →
        3 * sqdist (rows.getD i []) (rows.getD j []) = 2 * n * ((n : ℤ) ^ 2 - 1)) ∧
      (lab.getD i 0 ≠ lab.getD j 0 →
        3 * sqdist (rows.getD i []) (rows.getD j []) = 2 * k * ((n : ℤ) ^ 2 - 1)) :=
  two_distances_olh n k g s rows lab h hsg hkg hc

open Classical in
/-- **Theorem 5, equality.**  Suppose that no two runs are at squared distance less than `2kS/n`.
Call two runs of the same class when they are equal or at squared distance `2S` (`SameClass`).  Then
two runs of different classes are at squared distance `2kS/n`, being of the same class is transitive,
every class has `n/(n − k)` runs, and every column sums to zero on every class. -/
theorem theorem5_equality {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows)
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

/-- **Corollary 1.**  Let `n` be even and `1 ≤ k < n`.  If `2(n − k)` does not divide `n`, every
OLH(n, k) has two runs at squared distance less than `2kS/n`. -/
theorem corollary1 {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows)
    (hn2 : n % 2 = 0) (hk1 : 1 ≤ k) (hk : k < n) (hdiv : ¬ 2 * (n - k) ∣ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * sqdist (rows.getD i []) (rows.getD j []) < 2 * k * ((n : ℤ) ^ 2 - 1) :=
  below_bound_of_parity h hn2 hk1 hk hdiv

/-- **Corollary 1, `n − 4` columns.**  A design with an even number `n` of runs and `n − 4` columns
can attain the bound only if 8 divides `n`. -/
theorem corollary1_sub_four {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows)
    (hk : k + 4 = n) (hn2 : n % 2 = 0) (h8 : n % 8 ≠ 0) (hn6 : 6 ≤ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * sqdist (rows.getD i []) (rows.getD j []) < 2 * k * ((n : ℤ) ^ 2 - 1) :=
  below_bound_sub_four h hk hn2 h8 hn6

/-- **Corollary 1, 52 runs.**  Every OLH(52, 48) has two runs closer than the bound. -/
theorem corollary1_52_48 {rows : List (List ℤ)} (h : IsOLH 52 48 rows) :
    ∃ i j, i < 52 ∧ j < 52 ∧ i ≠ j ∧
      3 * sqdist (rows.getD i []) (rows.getD j []) < 2 * (48 : ℕ) * (((52 : ℕ) : ℤ) ^ 2 - 1) :=
  below_bound_52_48 h

end OLH
