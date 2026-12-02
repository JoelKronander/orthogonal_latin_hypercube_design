import Remarks.Border
import Remarks.Couple
import Remarks.Multiples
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
correlations of Section 4.1, the seven designs from the coupling in Section 4.3 and the distances between
the runs of the designs of Section 5 are checked by the programs `second_order.py`, `couple.py` and
`distances.py` in `../programs`, with exact integer arithmetic.
-/

namespace OLH

open OLHForms OLHTour OLHCouple OLHDist OLHCirc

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

/-! ## Section 4.1: grid designs -/

/-- Grid designs, the equations: if `a_t + i b_t = (e + g i)(x_t + i y_t)` for every `t`, the sum of the
autocorrelations of `a` and `b` is `e² + g²` times that of `x` and `y`. -/
theorem grid_designs_equations (q : ℕ) (e g : ℤ) (x y a b : ℕ → ℤ)
    (ha : ∀ t, a t = e * x t - g * y t) (hb : ∀ t, b t = g * x t + e * y t) (s : ℕ) :
    pcc q a a s + pcc q b b s = (e * e + g * g) * (pcc q x x s + pcc q y y s) :=
  grid_paf q e g x y a b ha hb s

/-- Grid designs: if `I² ≡ -1` and `g ≡ I e` modulo `p`, then `b_t ≡ I a_t` modulo `p`. -/
theorem grid_designs_congruence {p I e g : ℤ} (hI : p ∣ I * I + 1) (hg : p ∣ g - I * e) (x y : ℤ) :
    p ∣ (g * x + e * y) - I * (e * x - g * y) :=
  grid_congr hI hg x y

/-- Grid designs, the columns: if `b_t ≡ I a_t` for every `t` and the border has `W_r ≡ I V_r`, then in
the design of Proposition 1 every entry of column `q + l` is congruent to `I` times the entry of
column `l` in the same run. -/
theorem grid_designs_columns (q f : ℕ) (a b V W : ℕ → ℤ) {p I : ℤ} (hI : p ∣ I * I + 1)
    (hab : ∀ t, p ∣ b t - I * a t) (hVW : ∀ r, p ∣ W r - I * V r) {l : ℕ} (hl : l < q) :
    ∀ z ∈ List.zip (col (tcb q f a b V W) l) (col (tcb q f a b V W) (q + l)),
      p ∣ z.2 - I * z.1 :=
  grid_columns q f a b V W hI hab hVW hl

/-- Grid designs, the distance: two runs with the entries `(x, y)` and `(x', y')` in the columns `l` and
`q + l` are at squared distance at least `4 p` in these two columns. -/
theorem grid_designs_distance {p I x x' y y' : ℤ} (hp : 0 < p) (hodd : p % 2 = 1)
    (hI : p ∣ I * I + 1) (hy : p ∣ y - I * x) (hy' : p ∣ y' - I * x') (hx2 : 2 ∣ x - x')
    (hy2 : 2 ∣ y - y') (hne : x ≠ x') :
    4 * p ≤ (x - x') * (x - x') + (y - y') * (y - y') :=
  grid_distance hp hodd hI hy hy' hx2 hy2 hne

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

/-! ## Section 4.2: the smallest start of the doubling step -/

/-- From the design with two runs and one column, `t` doubling steps give `2^(t+1)` runs and `2^t` columns. -/
theorem doubling_from_two_runs (t : Nat) :
    ∃ rows : List (List Int), IsOLH (2 ^ t * 2) (2 ^ t) rows :=
  half_columns_doubling t

/-! ## Section 4.2: the doubling step in matrix form, for arbitrary designs -/

/-- **The doubling step in matrix form, one step.**  `AdjF n P D` says that `P` and `D` are lists of
columns `(x, s)` with `n` runs: the columns `x` form two orthogonal Latin hypercubes `X` and `Y`, the
sign columns `s` of each list are mutually orthogonal, no two runs with the same sign in `s` have
opposite entries in `x`, and `XᵀT = SᵀY`.  The step gives the same for `2n` runs, with the columns
`(X + nS, Y − nT; X − nS, −Y − nT)` and `(Y − nT, X + nS; Y + nT, −X + nS)`. -/
theorem doubling_matrix_step (n : Nat) (P D : List SCol) (h : AdjF n P D) :
    AdjF (n + n) (dstep n n P D) (dstep (-(n : Int)) n D P) :=
  adjF_step n P D h

/-- **The doubling step in matrix form.**  After `t` steps: an orthogonal Latin hypercube with `2^t n`
runs and `2^t K` columns. -/
theorem doubling_matrix (n K t : Nat) (P D : List SCol) (h : AdjF n P D) (hP : P.length = K)
    (hD : D.length = K) : HasOLH (2 ^ t * n) (2 ^ t * K) :=
  doubling n K t P D h hP hD

/-! ## Section 4.3 and Appendix B.2: multiples of 16 and of 28, and squares -/

/-- Lemma 2 with the design of Theorem 2: 14 columns for every multiple of 16. -/
theorem multiples_of_16 (m : ℕ) : ∃ D : List (List ℤ), IsOLH (16 * m) 14 D :=
  exists_olh_mul_16 m

/-- 26 columns for every multiple of 28. -/
theorem multiples_of_28 (m : ℕ) : ∃ D : List (List ℤ), IsOLH (28 * m) 26 D :=
  exists_olh_mul_28 m

/-- The coupling of Lin, Mukerjee and Tang (2009): for a prime power `q`, an OLH(q, p) gives an orthogonal
Latin hypercube with `q²` runs and `2⌊(q + 1)/2⌋ p` columns. -/
theorem squares {q p : ℕ} (hq : IsPrimePow q)
    (h : ∃ L : List (List ℤ), IsOLH q p L) :
    ∃ D : List (List ℤ), IsOLH (q * q) (p * (2 * ((q + 1) / 2))) D :=
  exists_couple_primePow hq h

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

/-- **Circulant blocks, Proposition 2.**  Under conditions (i) and (iii) of Proposition 2, with `ρ` the
squared length of a column of `K`, two different runs of the same block of the Goethals–Seidel array
are at squared distance `2S`. -/
theorem circulant_blocks_2 (q f z : ℕ) (a b c d k0 : ℕ → ℤ) (rho : ℤ)
    (hp0 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range q).map (fun t => -c t) ++ (List.range q).map (fun t => -d t) ++
      (List.range f).map k0 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hk00 : ((List.range f).map (fun r => k0 r * k0 r)).sum = rho)
    (h3 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s + pcc q c c s + pcc q d d s = -rho)
    {i i' : ℕ} (hi : i < q) (hi' : i' < q) (hne : i ≠ i') :
    3 * sqdist (gRow0 q a b c d i) (gRow0 q a b c d i') =
        2 * ((q + q + q + q + f + z : ℕ) : ℤ) * (((q + q + q + q + f + z : ℕ) : ℤ) ^ 2 - 1) ∧
      3 * sqdist (gRow1 q a b c d i) (gRow1 q a b c d i') =
        2 * ((q + q + q + q + f + z : ℕ) : ℤ) * (((q + q + q + q + f + z : ℕ) : ℤ) ^ 2 - 1) ∧
      3 * sqdist (gRow2 q a b c d i) (gRow2 q a b c d i') =
        2 * ((q + q + q + q + f + z : ℕ) : ℤ) * (((q + q + q + q + f + z : ℕ) : ℤ) ^ 2 - 1) ∧
      3 * sqdist (gRow3 q a b c d i) (gRow3 q a b c d i') =
        2 * ((q + q + q + q + f + z : ℕ) : ℤ) * (((q + q + q + q + f + z : ℕ) : ℤ) ^ 2 - 1) :=
  block_distance4 q f z a b c d k0 rho hp0 hk00 h3 hi hi' hne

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

end OLH
