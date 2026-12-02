import Remarks.Border
import Remarks.Small
import Remarks.UpTo400
import Theorem1.Criterion
import Theorem2.Blocks
import Theorem2.Examples
import Theorem2.Grid
import Theorem3.Doubling
import Theorem5.PowersOfTwo

/-!
# The other statements of the paper that are checked

Statements that the paper makes outside its theorems, in the order of the paper.  The remark on the
multiples of 4 up to 400 (Section 3) is in `Remarks/UpTo400.lean` (`allowed400_eq`,
`allowed400_sum_of_two_squares`, `no_olh_upto_400`).

Statements about single designs, which are finite computations, are not here: the second-order
correlations of Section 4.1 and the distances between the runs of the designs of Section 5 are checked
by the programs `second_order.py` and `distances.py` in `../programs`, with exact integer arithmetic.
-/

namespace OLH

open OLHForms OLHDist OLHCirc

/-! ## Section 3: remarks on Theorem 1 -/

/-- For `n = 12m + 4`, the condition of Theorem 1 (a) holds exactly when `4m + 1` and `12m + 5` are both
sums of two squares. -/
theorem remark_twelve_m_plus_four (m : ℕ) :
    (∃ x y z : ℤ, z ≠ 0 ∧
        x * x + y * y = 3 * (((12 * m + 4 : ℕ) : ℤ) * ((12 * m + 4 : ℕ) : ℤ) - 1) * (z * z)) ↔
      (∃ a b : ℕ, 4 * m + 1 = a ^ 2 + b ^ 2) ∧ (∃ c d : ℕ, 12 * m + 5 = c ^ 2 + d ^ 2) :=
  law_iff_twelve m

/-! ## Section 4.1: the border -/

/-- The border equation `u² + r² = 2(n² − 1)/3` has a solution exactly when the equation of Theorem 1
has one. -/
theorem border_iff (n : ℕ) (hn : 2 ≤ n) :
    (∃ u r : ℕ, 3 * (u * u + r * r) + 2 = 2 * (n * n)) ↔
      ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = 3 * ((n : ℤ) * n - 1) * (z * z) :=
  border_iff_law n hn

/-- In every solution of the border equation, `u` and `r` are odd, different and smaller than `n`: two
different levels. -/
theorem border_levels (n u r : Nat) (h4 : n % 4 = 0)
    (h : 3 * (u * u + r * r) + 2 = 2 * (n * n)) :
    u % 2 = 1 ∧ r % 2 = 1 ∧ u ≠ r ∧ u < n ∧ r < n :=
  border_shape n u r h4 h

/-! ## Section 4.1: the grid designs of Theorem 2 -/

/-- Two levels of a design with an even number `n` of runs that are congruent modulo `n + 1` are equal. -/
theorem levels_modulo {n : ℕ} {x y : ℤ} (hn : n % 2 = 0) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxl : -(n : ℤ) < x) (hxu : x < n) (hyl : -(n : ℤ) < y) (hyu : y < n)
    (h : ((n : ℤ) + 1) ∣ x - y) : x = y :=
  levels_mod_inj hn hx hy hxl hxu hyl hyu h

/-- The designs with 16, 28 and 40 runs of Theorem 2 are grid designs, with `e + g i = 3 + 5 i`, `I = 13`,
with `3 + 7 i`, `I = 12` and with `1 + 9 i`, `I = 9`: the sequences `x`, `y`, and the congruence between the columns `l`
and `q + l` modulo 17, 29 and 41. -/
theorem grid_designs_16_28_40 :
    (∀ t, t < 7 → a16 t = 3 * x16 t - 5 * y16 t ∧ b16 t = 5 * x16 t + 3 * y16 t) ∧
    (∀ t, t < 13 → a28 t = 3 * x28 t - 7 * y28 t ∧ b28 t = 7 * x28 t + 3 * y28 t) ∧
    (∀ t, t < 19 → a40 t = 1 * x40 t - 9 * y40 t ∧ b40 t = 9 * x40 t + 1 * y40 t) ∧
    (∀ l, l < 7 → ∀ z ∈ List.zip (col (tcb 7 2 a16 b16 V16 W16) l)
      (col (tcb 7 2 a16 b16 V16 W16) (7 + l)), (z.2 - 13 * z.1) % 17 = 0) ∧
    (∀ l, l < 13 → ∀ z ∈ List.zip (col (tcb 13 2 a28 b28 V28 W28) l)
      (col (tcb 13 2 a28 b28 V28 W28) (13 + l)), (z.2 - 12 * z.1) % 29 = 0) ∧
    (∀ l, l < 19 → ∀ z ∈ List.zip (col (tcb 19 2 a40 b40 V40 W40) l)
      (col (tcb 19 2 a40 b40 V40 W40) (19 + l)), (z.2 - 9 * z.1) % 41 = 0) :=
  ⟨grid_16_14, grid_28_26, grid_40_38, grid_16_14_columns, grid_28_26_columns, grid_40_38_columns⟩

/-! ## Section 5: the designs that attain the distance bound -/

/-- **Circulant blocks, Proposition 1.**  Under conditions (i) and (ii) of Proposition 1, two different
runs of the block `(A, B)` are at squared distance `2S`, and so are two different runs of the block
`(−Bᵀ, Aᵀ)`.  (`3 d = 2n(n² − 1)` is `d = 2S`; the runs of the design are these rows by
`circulant_blocks_1_rows`.) -/
theorem circulant_blocks_1 (q f : ℕ) (a b V : ℕ → ℤ)
    (h1 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range f).map V).Perm (levels (q + q + f)))
    (h2 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s = -((List.range f).map (fun r => V r * V r)).sum)
    {i i' : ℕ} (hi : i < q) (hi' : i' < q) (hne : i ≠ i') :
    3 * sqdist (rowTop q a b i) (rowTop q a b i') =
        2 * ((q + q + f : ℕ) : ℤ) * (((q + q + f : ℕ) : ℤ) ^ 2 - 1) ∧
      3 * sqdist (rowMid q a b i) (rowMid q a b i') =
        2 * ((q + q + f : ℕ) : ℤ) * (((q + q + f : ℕ) : ℤ) ^ 2 - 1) :=
  block_distance q f a b V h1 h2 hi hi' hne

/-- The first `q` runs of the design of Proposition 1 are the rows of `(A, B)`, the next `q` runs the
rows of `(−Bᵀ, Aᵀ)`. -/
theorem circulant_blocks_1_rows (q f : ℕ) (a b V W : ℕ → ℤ) {i : ℕ} (hi : i < q) :
    (tcb q f a b V W).getD i [] = rowTop q a b i ∧
      (tcb q f a b V W).getD (q + i) [] = rowMid q a b i :=
  tcb_rows q f a b V W hi

/-- The designs of Theorem 3 (a), among them the design with 256 runs: there is a design with `n = 2^(2^k)`
runs and `n − 2` columns in which every two runs are at squared distance `2S` or `2S(n − 2)/n`, no two
runs are closer than the bound of Theorem 5, and both distances occur. -/
theorem distances_theorem3_a (k : ℕ) (hk : 2 ≤ k) :
    ∃ rows : List (List ℤ), IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) rows ∧
      (∀ i j, i < 2 ^ (2 ^ k) → j < 2 ^ (2 ^ k) → i ≠ j →
        3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k) : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1) ∨
          3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (∀ i j, i < 2 ^ (2 ^ k) → j < 2 ^ (2 ^ k) → i ≠ j →
        2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1) ≤
          3 * sqdist (rows.getD i []) (rows.getD j [])) ∧
      (∃ i j, i < 2 ^ (2 ^ k) ∧ j < 2 ^ (2 ^ k) ∧ i ≠ j ∧
        3 * sqdist (rows.getD i []) (rows.getD j []) =
          2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (∃ i j, i < 2 ^ (2 ^ k) ∧ j < 2 ^ (2 ^ k) ∧ i ≠ j ∧
        3 * sqdist (rows.getD i []) (rows.getD j []) =
          2 * ((2 ^ (2 ^ k) : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) :=
  rule_attains_all k hk

/-- The designs of Theorem 3 (b): with `n = 2^(2^k + t)` runs and `K = n − 2^(t+1)` columns, every two runs are
at squared distance `2S` or `2KS/n`, no two runs are closer than the bound of Theorem 5, and two runs are at
that distance. -/
theorem distances_theorem3_b (k t : ℕ) (hk : 2 ≤ k) :
    ∃ rows : List (List ℤ), IsOLH (2 ^ (2 ^ k + t)) (2 ^ (2 ^ k + t) - 2 ^ (t + 1)) rows ∧
      (∀ i j, i < 2 ^ (2 ^ k + t) → j < 2 ^ (2 ^ k + t) → i ≠ j →
        3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k + t) : ℕ) : ℤ) * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1) ∨
          3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k + t) - 2 ^ (t + 1) : ℕ) : ℤ)
              * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (∀ i j, i < 2 ^ (2 ^ k + t) → j < 2 ^ (2 ^ k + t) → i ≠ j →
        2 * ((2 ^ (2 ^ k + t) - 2 ^ (t + 1) : ℕ) : ℤ) * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1) ≤
          3 * sqdist (rows.getD i []) (rows.getD j [])) ∧
      (∃ i j, i < 2 ^ (2 ^ k + t) ∧ j < 2 ^ (2 ^ k + t) ∧ i ≠ j ∧
        3 * sqdist (rows.getD i []) (rows.getD j []) =
          2 * ((2 ^ (2 ^ k + t) - 2 ^ (t + 1) : ℕ) : ℤ)
            * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1)) :=
  pow_two_attains_all k t hk

/-! ## Section 6: small run sizes -/

/-- **Section 6, small run sizes.**  `k*(11)`, `k*(12)` and `k*(13)` are each 8 or 9.  (The designs with 11, 12 and 13 runs are in `Remarks/Small.lean`.) -/
theorem small_run_sizes :
    (HasOLH 11 8 ∧ ColsLe 11 9) ∧ (HasOLH 12 8 ∧ ColsLe 12 9) ∧ (HasOLH 13 8 ∧ ColsLe 13 9) :=
  ⟨kstar_11_bounds, kstar_12_bounds,
   ⟨exists_olh_13_8, fun _ _ h => odd_bound_upto_61 (i := 4) (by norm_num) h⟩⟩

end OLH
