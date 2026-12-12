import Theorem4.Shadow
import Theorem4.Converse
import Theorem4.SecondOrder

/-!
# Theorem 4 (distances between runs), Corollary 1 and Proposition 3

**Theorem 4.** Let `D` be an OLH(n, k) with `k ≤ n − 2`.  The smallest squared distance between two
runs of `D` is at most `2kS/n`, where `S = n(n² − 1)/3` is the squared length of a column.  Equality
holds exactly when the runs split into `n − k` parts of `n/(n − k)` runs each on which every column
sums to zero.  In that case two runs of the same part are at squared distance `2S`, and two runs of
different parts are at squared distance `2kS/n`.

**Corollary 1.** Let `n` be even and `1 ≤ k ≤ n − 2`.  If `2(n − k)` does not divide `n`, then every
OLH(n, k) has two runs at squared distance less than `2kS/n`.

**Proposition 3.** Let `D` be an OLH(n, k) with entries `x_il`, and for columns `a`, `b`, `c` let
`t_abc = Σ_i x_ia x_ib x_ic`.  Then `Σ_{a,b,c} t_abc² ≥ k(2k − n)S³/n`, the sum being over all ordered
triples of columns, and equality holds exactly when no two runs are at squared distance less than
`2kS/n`.

Distances are written without fractions: `3 d ≤ 2k(n² − 1)` is `d ≤ 2kS/n`, and `3 d = 2n(n² − 1)` is
`d = 2S`; in Proposition 3, `27 T ≥ k(2k − n) n²(n² − 1)³` is `T ≥ k(2k − n)S³/n`.  The proof is that of
the paper (Section 5), written with the inner products of the runs `b_ij = S(δ_ij − R_ij)` and their
squared distances `t_ij = 2S(1 − L_ij)` in place of `R_ij` and `L_ij`.  The
files are in `Theorem4/`.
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

/-- **Proposition 3, the cubes.**  For any integer array `x` with `n` rows and `k` columns, the sum of
the squares of `t_abc = Σ_i x_ia x_ib x_ic` over all ordered triples of columns is the sum of the cubes
of the inner products of the rows. -/
theorem proposition3_cubes (n k : ℕ) (x : ℕ → ℕ → ℤ) :
    ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, (∑ i ∈ range n, x i a * x i b * x i c) ^ 2
      = ∑ i ∈ range n, ∑ j ∈ range n, (∑ l ∈ range k, x i l * x j l) ^ 3 :=
  T3_sq_sum n k x

/-- **Proposition 3, the bound.**  In an OLH(n, k), `Σ_{a,b,c} t_abc² ≥ k(2k − n)S³/n`. -/
theorem proposition3_bound {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows) (hn2 : 2 ≤ n) :
    (k : ℤ) * (2 * k - n) * ((n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) ^ 3)
      ≤ 27 * ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k,
          (∑ i ∈ range n, ent rows i a * ent rows i b * ent rows i c) ^ 2 := by
  have h1 := three_columns_bound h hn2
  have h3 := three_colN n
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold T3 at h1
  refine le_of_mul_le_mul_left ?_ hn0
  have e : (n : ℤ) * ((k : ℤ) * (2 * k - n) * ((n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) ^ 3))
      = 27 * ((k : ℤ) * (2 * k - n) * (colN n) ^ 3) := by
    rw [show (27 : ℤ) * ((k : ℤ) * (2 * k - n) * (colN n) ^ 3)
      = (k : ℤ) * (2 * k - n) * (3 * colN n) ^ 3 by ring, h3]
    ring
  rw [e]
  linarith

/-- **Proposition 3, equality.**  The bound is an equality exactly when no two runs are at squared
distance less than `2kS/n`, the bound of Theorem 4. -/
theorem proposition3_equality {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows) (hn2 : 2 ≤ n)
    (hk : k ≤ n) :
    27 * ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k,
        (∑ i ∈ range n, ent rows i a * ent rows i b * ent rows i c) ^ 2
      = (k : ℤ) * (2 * k - n) * ((n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) ^ 3) ↔
    ∀ i j, i < n → j < n → i ≠ j →
      2 * k * ((n : ℤ) ^ 2 - 1) ≤ 3 * sqdist (rows.getD i []) (rows.getD j []) := by
  rw [← three_columns_eq_iff h hn2 hk]
  have h3 := three_colN n
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold T3
  have e : (n : ℤ) * ((k : ℤ) * (2 * k - n) * ((n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) ^ 3))
      = 27 * ((k : ℤ) * (2 * k - n) * (colN n) ^ 3) := by
    rw [show (27 : ℤ) * ((k : ℤ) * (2 * k - n) * (colN n) ^ 3)
      = (k : ℤ) * (2 * k - n) * (3 * colN n) ^ 3 by ring, h3]
    ring
  constructor
  · intro h1
    have h2 : (27 : ℤ) * (n * ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k,
        (∑ i ∈ range n, ent rows i a * ent rows i b * ent rows i c) ^ 2)
        = 27 * ((k : ℤ) * (2 * k - n) * (colN n) ^ 3) := by
      rw [← e, ← h1]; ring
    exact mul_left_cancel₀ (by norm_num) h2
  · intro h1
    have h2 : (n : ℤ) * (27 * ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k,
        (∑ i ∈ range n, ent rows i a * ent rows i b * ent rows i c) ^ 2)
        = n * ((k : ℤ) * (2 * k - n) * ((n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) ^ 3)) := by
      rw [e, ← h1]; ring
    exact mul_left_cancel₀ hn0 h2

end OLH
