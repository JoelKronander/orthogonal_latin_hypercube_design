import Designs.Distances.NMinusFour
import Designs.Distances.Runs16and28
import Designs.Distances.Run40_38
import Designs.SecondOrder.Run40
import Designs.SecondOrder.Runs16and28
import Remarks.Border
import Remarks.CoupleExamples
import Remarks.Multiples
import Remarks.UpTo400
import Theorem1.Criterion
import Theorem2.Blocks
import Theorem3.Doubling
import Theorem5.PowersOfTwo

/-!
# The other statements of the paper that are checked

Statements that the paper makes outside its theorems, in the order of the paper.  The remark on the
multiples of 4 up to 400 (Section 3) is in `Remarks/UpTo400.lean` (`allowed400_eq`,
`allowed400_sum_of_two_squares`, `no_olh_upto_400`).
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

/-! ## Section 4.1: the border, and second-order effects -/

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

/-- `t16` is the list of the columns of the design with 16 runs and 14 columns. -/
theorem second_order_16_columns : colsOf 14 m16 = t16 :=
  t16_eq

/-- 16 runs: every correlation between a column and a square or a product of two columns is at most
0.706 in absolute value (`S = 1360` is the squared length of a column) … -/
theorem second_order_16_le : aliasLe 16 1360 706 t16 = true :=
  alias_16_le

/-- … and one of them is at least 0.705. -/
theorem second_order_16_ge : aliasGe 16 1360 705 t16_1 t16_0 t16_3 = true :=
  alias_16_ge

/-- The columns of the design with 28 runs and 26 columns. -/
theorem second_order_28_columns : colsOf 26 m28 = t28 :=
  t28_eq

/-- 28 runs: at most 0.588 … -/
theorem second_order_28_le : aliasLe 28 7308 588 t28 = true :=
  alias_28_le

/-- … and at least 0.587. -/
theorem second_order_28_ge : aliasGe 28 7308 587 t28_23 t28_13 t28_14 = true :=
  alias_28_ge

/-- The columns of the design with 40 runs and 38 columns. -/
theorem second_order_40_columns : colsOf40 38 m40 = t40 :=
  t40_eq

/-- 40 runs: at most 0.560 … -/
theorem second_order_40_le : aliasLe40 40 21320 560 t40 = true :=
  alias_40_le

/-- … and at least 0.559. -/
theorem second_order_40_ge : aliasGe40 40 21320 559 t40_22 t40_19 t40_27 = true :=
  alias_40_ge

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

/-- With the designs of Table 2 as base: 96 columns for 121 runs, -/
theorem squares_121 : ∃ D : List (List ℤ), IsOLH 121 96 D :=
  exists_olh_121_96

/-- 216 for 289, -/
theorem squares_289 : ∃ D : List (List ℤ), IsOLH 289 216 D :=
  exists_olh_289_216

/-- 280 for 361, -/
theorem squares_361 : ∃ D : List (List ℤ), IsOLH 361 280 D :=
  exists_olh_361_280

/-- 432 for 529, -/
theorem squares_529 : ∃ D : List (List ℤ), IsOLH 529 432 D :=
  exists_olh_529_432

/-- 468 for 625, -/
theorem squares_625 : ∃ D : List (List ℤ), IsOLH 625 468 D :=
  exists_olh_625_468

/-- 616 for 729 -/
theorem squares_729 : ∃ D : List (List ℤ), IsOLH 729 616 D :=
  exists_olh_729_616

/-- and 780 for 841. -/
theorem squares_841 : ∃ D : List (List ℤ), IsOLH 841 780 D :=
  exists_olh_841_780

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

/-- 16 runs, 14 columns: every two runs are at squared distance `2S = 2720` or `2S(n − 2)/n = 2380`, -/
theorem distances_16 : twoDist m16 2720 2380 = true :=
  dist_16

/-- and both distances occur. -/
theorem distances_16_max : sqdist (m16.getD 0 []) (m16.getD 1 []) = 2720 :=
  dist_16_max

theorem distances_16_min : sqdist (m16.getD 0 []) (m16.getD 7 []) = 2380 :=
  dist_16_min

/-- 28 runs, 26 columns: 14616 or 13572. -/
theorem distances_28 : twoDist m28 14616 13572 = true :=
  dist_28

theorem distances_28_max : sqdist (m28.getD 0 []) (m28.getD 1 []) = 14616 :=
  dist_28_max

theorem distances_28_min : sqdist (m28.getD 0 []) (m28.getD 13 []) = 13572 :=
  dist_28_min

/-- 40 runs, 38 columns: 42640 or 40508. -/
theorem distances_40 : twoDist40 m40 42640 40508 = true :=
  dist_40

theorem distances_40_max : sqdist40 (m40.getD 0 []) (m40.getD 1 []) = 42640 :=
  dist_40_max

theorem distances_40_min : sqdist40 (m40.getD 0 []) (m40.getD 19 []) = 40508 :=
  dist_40_min

/-- 32 runs, 28 columns (Proposition 2): `2S = 21824` or `2S(n − 4)/n = 19096`. -/
theorem distances_32 : ∀ i, i < 32 → rowTwoDist fc32 21824 19096 i = true :=
  dist_32_28

theorem distances_32_both : (hasDist fc32 21824 && hasDist fc32 19096) = true :=
  dist_32_28_both

/-- 40 runs, 36 columns (Proposition 2): 42640 or 38376. -/
theorem distances_40_36 : ∀ i, i < 40 → rowTwoDist fc40 42640 38376 i = true :=
  dist_40_36

theorem distances_40_36_both : (hasDist fc40 42640 && hasDist fc40 38376) = true :=
  dist_40_36_both

/-- 56 runs, 52 columns (Theorem 2): 117040 or 108680. -/
theorem distances_56 : ∀ i, i < 56 → rowTwoDist fc56 117040 108680 i = true :=
  dist_56_52

theorem distances_56_both : (hasDist fc56 117040 && hasDist fc56 108680) = true :=
  dist_56_52_both

/-- 64 runs, 60 columns (Section 4.2): 174720 or 163800. -/
theorem distances_64 : ∀ i, i < 64 → rowTwoDist rule64 174720 163800 i = true :=
  dist_64_60

theorem distances_64_both : (hasDist rule64 174720 && hasDist rule64 163800) = true :=
  dist_64_60_both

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
