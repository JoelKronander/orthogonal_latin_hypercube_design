import Remarks.Border
import Theorem1
import Remarks.UpTo400
import Theorem1.Criterion
import Theorem2.Blocks
import Theorem2.Grid
import Theorem5.Rule
import Theorem5.Border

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

/-! ## Section 4.1: grid designs

The designs with 16, 28 and 40 runs of Theorem 2 have `a_t + i b_t = (e + g i)(x_t + i y_t)`; that they do
is checked by the program `programs/two_circulant/grid_family.py`.  These are the general statements
behind the remark of Section 4.1. -/

/-- **Grid designs, the equations.**  If `a_t + i b_t = (e + g i)(x_t + i y_t)` for every `t`, the sum of the
autocorrelations of `a` and `b` is `e² + g²` times that of `x` and `y`. -/
theorem grid_designs_equations (q : ℕ) (e g : ℤ) (x y a b : ℕ → ℤ)
    (ha : ∀ t, a t = e * x t - g * y t) (hb : ∀ t, b t = g * x t + e * y t) (s : ℕ) :
    pcc q a a s + pcc q b b s = (e * e + g * g) * (pcc q x x s + pcc q y y s) :=
  grid_paf q e g x y a b ha hb s

/-- **Grid designs, the sequences.**  If `I² ≡ -1` and `g ≡ I e` modulo `p`, then `b_t ≡ I a_t` modulo `p`. -/
theorem grid_designs_congruence {p I e g : ℤ} (hI : p ∣ I * I + 1) (hg : p ∣ g - I * e) (x y : ℤ) :
    p ∣ (g * x + e * y) - I * (e * x - g * y) :=
  grid_congr hI hg x y

/-- **Grid designs, the columns.**  If `b_t ≡ I a_t` for every `t` and the border has `W_r ≡ I V_r`, then in
the design of Proposition 1 every entry of column `q + l` is congruent to `I` times the entry of
column `l` in the same run. -/
theorem grid_designs_columns (q f : ℕ) (a b V W : ℕ → ℤ) {p I : ℤ} (hI : p ∣ I * I + 1)
    (hab : ∀ t, p ∣ b t - I * a t) (hVW : ∀ r, p ∣ W r - I * V r) {l : ℕ} (hl : l < q) :
    ∀ z ∈ List.zip (col (tcb q f a b V W) l) (col (tcb q f a b V W) (q + l)),
      p ∣ z.2 - I * z.1 :=
  grid_columns q f a b V W hI hab hVW hl

/-- **Grid designs, the distance.**  Two runs with the entries `(x, y)` and `(x', y')` in the columns `l` and
`q + l` are at squared distance at least `4 p` in these two columns. -/
theorem grid_designs_distance {p I x x' y y' : ℤ} (hp : 0 < p) (hodd : p % 2 = 1)
    (hI : p ∣ I * I + 1) (hy : p ∣ y - I * x) (hy' : p ∣ y' - I * x') (hx2 : 2 ∣ x - x')
    (hy2 : 2 ∣ y - y') (hne : x ≠ x') :
    4 * p ≤ (x - x') * (x - x') + (y - y') * (y - y') :=
  grid_distance hp hodd hI hy hy' hx2 hy2 hne

/-! ## Section 4.1: the levels modulo `n + 1` -/

/-- Two levels of a design with an even number `n` of runs that are congruent modulo `n + 1` are equal. -/
theorem levels_modulo {n : ℕ} {x y : ℤ} (hn : n % 2 = 0) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxl : -(n : ℤ) < x) (hxu : x < n) (hyl : -(n : ℤ) < y) (hyu : y < n)
    (h : ((n : ℤ) + 1) ∣ x - y) : x = y :=
  levels_mod_inj hn hx hy hxl hxu hyl hyu h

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

/-- **Circulant blocks with the border of two rows.**  A design of Proposition 1 whose border rows are
`(u, r)` and `(r, −u)`, that is, `V = (u, r)` and `W = (r, −u)`, attains the bound of Theorem 5.  Its runs
form two classes, the first `q` runs with the second border run and the next `q` runs with the first
border run (`borderClass q` is the class of a run).  Two runs of the same class are at squared distance
`2S`, and two runs of different classes at `2(n − 2)S/n`.  The hypotheses are conditions (i) and (ii) of
Proposition 1; condition (iii) holds for this border. -/
theorem circulant_blocks_border (q : ℕ) (a b V W : ℕ → ℤ)
    (h1 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range 2).map V).Perm (levels (q + q + 2)))
    (h1' : ((List.range q).map a ++ (List.range q).map b ++
      (List.range 2).map W).Perm (levels (q + q + 2)))
    (h2 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s = -((List.range 2).map (fun r => V r * V r)).sum)
    (hW0 : W 0 = V 1) (hW1 : W 1 = -V 0) :
    ∀ i j, i < q + q + 2 → j < q + q + 2 → i ≠ j →
      (borderClass q i = borderClass q j →
        3 * sqdist ((tcb q 2 a b V W).getD i []) ((tcb q 2 a b V W).getD j []) =
          2 * ((q + q + 2 : ℕ) : ℤ) * (((q + q + 2 : ℕ) : ℤ) ^ 2 - 1)) ∧
      (borderClass q i ≠ borderClass q j →
        3 * sqdist ((tcb q 2 a b V W).getD i []) ((tcb q 2 a b V W).getD j []) =
          2 * ((q + q : ℕ) : ℤ) * (((q + q + 2 : ℕ) : ℤ) ^ 2 - 1)) :=
  border_two_distances q a b V W h1 h1' h2 hW0 hW1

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

end OLH
