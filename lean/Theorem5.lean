import Theorem5.Converse
import Theorem5.TwoClasses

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

The last section, on designs with `n − 2` columns, is not in the paper.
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

/-! ## Designs with `n − 2` columns (not in the paper)

When `(n² − 1)/3` is squarefree, every design with `n − 2` columns attains the bound of Theorem 5, with
two classes.  The proof is in `Theorem5/TwoClasses.lean`: a nonzero integer vector `w` orthogonal to the
columns and to the constant vector exists; with `A = (n² − 1)/3` and `t_i = (n − 1)A − |x_i|²`, where
`x_i` is the run `i`, one has `|w|² t_i = n A w_i²` and, by the determinant of the array with the two
columns `1` and `w` added, `A t_i` is a perfect square; `t_i` is odd, so `A` divides `t_i` and
`t_i ≥ A`; the `t_i` sum to `n A`, so `t_i = A` and all `w_i²` are equal. -/

/-- **Two classes.**  Let `n ≥ 4` be even and not divisible by 3, and let `(n² − 1)/3` be squarefree.
Then the runs of every orthogonal Latin hypercube with `n` runs and `n − 2` columns carry signs
`e i = ±1`, half of each, such that

* every column sums to zero against the signs, so it sums to zero on the runs of either sign;
* every run has squared length `(n − 2)(n² − 1)/3`;
* two runs with the same sign are at squared distance `2S` and have inner product `−2(n² − 1)/3`;
* two runs with different signs are at squared distance `2S(n − 2)/n` and are orthogonal.

(If 3 divides `n`, or `n ≡ 2 (mod 4)`, or `n ≡ 8 (mod 12)`, no such design exists, by Theorem 1.) -/
theorem two_classes {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : IsOLH n (n - 2) rows) :
    ∃ e : ℕ → ℤ, (∀ i, i < n → e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range n, e i = 0 ∧
      (∀ l, l < n - 2 → ∑ i ∈ range n, e i * ent rows i l = 0) ∧
      (∀ i, i < n →
        3 * ∑ l ∈ range (n - 2), ent rows i l * ent rows i l = ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 1)) ∧
      ∀ i j, i < n → j < n → i ≠ j →
        (e i = e j →
          3 * sqdist (rows.getD i []) (rows.getD j []) = 2 * n * ((n : ℤ) ^ 2 - 1) ∧
          3 * ∑ l ∈ range (n - 2), ent rows i l * ent rows j l = -2 * ((n : ℤ) ^ 2 - 1)) ∧
        (e i ≠ e j →
          3 * sqdist (rows.getD i []) (rows.getD j []) = 2 * ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 1) ∧
          ∑ l ∈ range (n - 2), ent rows i l * ent rows j l = 0) :=
  two_classes_olh hn h2 h3 hsf h

/-- **Two classes, the bound.**  Under the same hypotheses no two runs are closer than the bound of
Theorem 5 (so `theorem5_equality` applies). -/
theorem two_classes_attain {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : IsOLH n (n - 2) rows) :
    ∀ i j, i < n → j < n → i ≠ j →
      2 * ((n - 2 : ℕ) : ℤ) * ((n : ℤ) ^ 2 - 1) ≤ 3 * sqdist (rows.getD i []) (rows.getD j []) :=
  two_classes_far hn h2 h3 hsf h

/-- **Two classes, the numbers of runs.**  `(n² − 1)/3` is squarefree for `n = 4, 16, 40, 52, 88` and
`256`, and it is not for `n = 28`. -/
theorem two_classes_run_sizes :
    Squarefree ((4 * 4 - 1) / 3) ∧ Squarefree ((16 * 16 - 1) / 3) ∧
    Squarefree ((40 * 40 - 1) / 3) ∧ Squarefree ((52 * 52 - 1) / 3) ∧
    Squarefree ((88 * 88 - 1) / 3) ∧ Squarefree ((256 * 256 - 1) / 3) ∧
    ¬ Squarefree ((28 * 28 - 1) / 3) :=
  squarefree_examples

/-- **Two classes, 52 runs.**  In every orthogonal Latin hypercube with 52 runs and 50 columns the
runs split into two halves of 26 on which every column sums to zero; every run has squared length
45050; two runs of the same half have inner product −1802, and two runs of different halves are
orthogonal. -/
theorem two_classes_52 {rows : List (List ℤ)} (h : IsOLH 52 50 rows) :
    ∃ e : ℕ → ℤ, (∀ i, i < 52 → e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range 52, e i = 0 ∧
      (∀ l, l < 50 → ∑ i ∈ range 52, e i * ent rows i l = 0) ∧
      (∀ i, i < 52 → ∑ l ∈ range 50, ent rows i l * ent rows i l = 45050) ∧
      ∀ i j, i < 52 → j < 52 → i ≠ j →
        (e i = e j → ∑ l ∈ range 50, ent rows i l * ent rows j l = -1802) ∧
        (e i ≠ e j → ∑ l ∈ range 50, ent rows i l * ent rows j l = 0) := by
  obtain ⟨e, he, h0, hx, hlen, hd⟩ :=
    two_classes_olh (n := 52) (by norm_num) (by norm_num) (by norm_num) squarefree_examples.2.2.2.1 h
  refine ⟨e, he, h0, hx, fun i hi => ?_, fun i j hi hj hij => ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · have := hlen i hi
    norm_num at this
    omega
  · have := ((hd i j hi hj hij).1 hl).2
    norm_num at this
    omega
  · exact ((hd i j hi hj hij).2 hl).2

end OLH
