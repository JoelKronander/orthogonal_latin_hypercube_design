import Theorem4
import Theorem4.SecondOrder

/-!
# Two further statements on distances (proved here, not printed in the paper)

Section 5 of the paper mentions both after the proof of Theorem 4.  Until 12 December 2026 they were
printed there, as Corollary 1 and as the proposition on second-order effects.

**The parts have an even number of runs** (`distance_corollary`).  Let `n` be even and
`1 ≤ k ≤ n − 2`.  If `2(n − k)` does not divide `n`, then every OLH(n, k) has two runs at squared
distance less than `2kS/n`.  For even `n` every level is odd, so a part on which a column sums to zero
has an even number of runs, and by Theorem 4 a design that attains the bound has such parts, with
`n/(n − k)` runs each.

**Second-order terms** (`second_order_bound`, `second_order_equality`).  Let `D` be an OLH(n, k) with
entries `x_il`, and for columns `a`, `b`, `c` let `t_abc = Σ_i x_ia x_ib x_ic`, the inner product of
column `a` with the entrywise product of the columns `b` and `c`.  Then
`Σ_{a,b,c} t_abc² ≥ k(2k − n)S³/n`, the sum being over all ordered triples of columns, and equality
holds exactly when no two runs are at squared distance less than `2kS/n`.

The statements are written without fractions: `27 T ≥ k(2k − n) n²(n² − 1)³` is `T ≥ k(2k − n)S³/n`.
The proofs are in `Theorem4/Converse.lean` and `Theorem4/SecondOrder.lean`.
-/

namespace OLH

open OLHDist Finset

/-- **The parts have an even number of runs.**  Let `n` be even and `1 ≤ k < n`.  If `2(n − k)` does not divide `n`, every
OLH(n, k) has two runs at squared distance less than `2kS/n`. -/
theorem distance_corollary {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows)
    (hn2 : n % 2 = 0) (hk1 : 1 ≤ k) (hk : k < n) (hdiv : ¬ 2 * (n - k) ∣ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * sqdist (rows.getD i []) (rows.getD j []) < 2 * k * ((n : ℤ) ^ 2 - 1) :=
  below_bound_of_parity h hn2 hk1 hk hdiv

/-- **The same for `n − 4` columns.**  A design with an even number `n` of runs and `n − 4` columns
can attain the bound only if 8 divides `n`. -/
theorem distance_corollary_sub_four {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows)
    (hk : k + 4 = n) (hn2 : n % 2 = 0) (h8 : n % 8 ≠ 0) (hn6 : 6 ≤ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * sqdist (rows.getD i []) (rows.getD j []) < 2 * k * ((n : ℤ) ^ 2 - 1) :=
  below_bound_sub_four h hk hn2 h8 hn6

/-- **Second-order terms, the cubes.**  For any integer array `x` with `n` rows and `k` columns, the sum of
the squares of `t_abc = Σ_i x_ia x_ib x_ic` over all ordered triples of columns is the sum of the cubes
of the inner products of the rows. -/
theorem second_order_cubes (n k : ℕ) (x : ℕ → ℕ → ℤ) :
    ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, (∑ i ∈ range n, x i a * x i b * x i c) ^ 2
      = ∑ i ∈ range n, ∑ j ∈ range n, (∑ l ∈ range k, x i l * x j l) ^ 3 :=
  T3_sq_sum n k x

/-- **Second-order terms, the bound.**  In an OLH(n, k), `Σ_{a,b,c} t_abc² ≥ k(2k − n)S³/n`. -/
theorem second_order_bound {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows) (hn2 : 2 ≤ n) :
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

/-- **Second-order terms, equality.**  The bound is an equality exactly when no two runs are at squared
distance less than `2kS/n`, the bound of Theorem 4. -/
theorem second_order_equality {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows) (hn2 : 2 ≤ n)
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
