# Lean proofs

The proofs of the paper are checked in Lean: every theorem, proposition and corollary is stated
here and has one proof, with one exception. The designs of Theorem 2 are tables and are checked by a
program, so Lean has the upper bounds of that theorem. The formal proofs follow the printed ones ("How
the proofs follow the paper" below), and the completion lemma of Section 3 is stated here too. The
statements are in seven files, named after the paper:

| File | What it states |
|---|---|
| `OLH.lean` | The definitions: `IsOLH n k D` (the list of rows `D` is an orthogonal Latin hypercube with n runs and k columns, in the integer scaling of Section 2), `HasOLH n k` (one exists), `ColsLe n k` (no design with n runs has more than k columns) and `KStar n k` (k\*(n) = k). |
| `Theorem1.lean` | Theorem 1 (upper bounds): the table of the paper (`theorem1`), the completion lemma, and the bounds in residue classes that the paper gives as consequences |
| `Theorem2.lean` | Theorem 2 (exact values) and Proposition 1 |
| `Theorem3.lean` | Theorem 3 (powers of two) and Proposition 2 |
| `Theorem4.lean` | Theorem 4 (distances between runs), Corollary 1 and Proposition 3 (second-order effects) |
| `Theorem5.lean` | Proposition 4 (designs with n − 2 columns) and Theorem 5 (they have two parts when (n² − 1)/3 is squarefree) |
| `Remarks.lean` | The other general statements of the paper that are checked: the remarks after the theorems |
| `TighterBounds.lean` | Upper bounds that are not in the paper: the prime 3 in the place of the prime p of the middle row of Theorem 1 (`colsLe_one_mod_four_three`, `colsLe_three_mod_four_three`); primes q ≡ 3 (mod 4) dividing n − 1 (`colsLe_three_mod_four_sub_prime`, e.g. `bound_419`, `bound_507`, `bound_659`; with it, `Theorem1.lean` and `Remarks.prime_divisor_bound`, the bounds in Lean equal the bound of rational quadratic forms at every run size up to 5000, which is a computation, `../programs/upper_bounds/rational_bound.py`, and not a theorem); k\*(n) ≤ n − 4 for n ≡ 1 (mod 4) with an even power of 3 (`colsLe_one_mod_four_three_even`, e.g. `bound_153`, `bound_369`); the 3-adic integral complement obstruction (`colsLe_three_adic_integral`, e.g. `bound_9`, `bound_81`, `bound_99`); and concrete bounds up to 200 plus 369, 419, 507 and 659. Checked with `lake env lean CheckTighter.lean`. |
| `ExactKStar.lean` | Complete machine-checked `KStar n k` (`HasOLH n k ∧ ColsLe n k`) theorems (zero `sorry`, zero `native_decide`, standard 3 axioms only): both infinite families `kstar_two_mod_four` (`k*(4m+2) = 1`) and `kstar_pow_two_pow_two` (`k*(2^(2^m)) = 2^(2^m) − 2`), small values `kstar_2, kstar_3, kstar_4, kstar_5, kstar_7`, the newly settled `kstar_13` (`k*(13) = 9`), all eight values of Theorem 2 (`theorem2_complete`: `13` from its table, `16, 28, 29, 33, 40, 52, 53` via `proposition1`), `kstar_256`, plus kernel-checked `HasOLH` lower-bound witnesses for the four C++-verified values `8, 9, 11, 12`. Checked with `lake env lean CheckKStar.lean`. |

`Examples.lean` applies the theorems at concrete run sizes, for example k\*(4) = 2, k\*(16) = 14 and
k\*(256) = 254, no design with 8 runs and 6 columns and none with 64 runs and 62 columns. It shows that the hypotheses of the theorems can be met; no other file uses it.

Each of these files is short: it restates the result in the words of the paper and proves it in one
line from the folder of the same name. To read what is proved, read these files; to read a proof, open
the folder.

Lean has the proofs and no designs. A design is a finite table, and a program checks it against the
definition with exact integer arithmetic: `../designs/check_designs.py` for every design file, among them
the eight designs of Theorem 2. So for Theorem 2 Lean has the upper bounds (`theorem2_upper`) and the
program has the designs. The designs of Theorem 3 are given by a rule and are proved in Lean for every
run size. The only table in these files is the design with 4 runs and 2 columns, which the proof of
Theorem 3 (b) needs. What the paper says about single designs (grid designs, distances between runs,
second-order correlations) is checked by the programs in `../programs`.

## Building

```sh
./build.sh
```

This needs [elan](https://github.com/leanprover/elan). It runs `lake exe cache get` (Lean 4.36.0,
Mathlib v4.36.0 and its prebuilt cache, about 6 GB), then `lake build`, then
`lake env lean Check.lean > check_output.txt`. After the download the build takes a few minutes on
two cores and needs about 4 GB of memory.

`Check.lean` prints the 51 statements of these files, in the order of the paper, each with the axioms it
depends on. `check_output.txt` is its output from our build; after yours, `git diff check_output.txt`
should show nothing. No theorem depends on an axiom other than the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No file contains `sorry` or `native_decide`.

## Independent checks

`check_output.txt` comes from a build that compiled the files one at a time with `lean -o`, in the order
of their imports, which is the compilation that `lake build` runs. On 11 December 2026 the compiled files
of that build were checked three more times (Lean 4.36.0, Mathlib v4.36.0):

| Check | Result |
|---|---|
| `leanchecker`, which replays the declarations of a compiled module through the Lean kernel: one call for each of the 49 modules (`Examples.lean`, `TighterBounds.lean` and `ExactKStar.lean` included, `Check.lean`, `CheckTighter.lean` and `CheckKStar.lean` not). The seven files that have a folder of the same name (`OLH.lean`, `Theorem1.lean` to `Theorem5.lean`, `Remarks.lean`) were replayed from a copy of the compiled file under another name, because the tool stops with a segmentation fault when it is called with such a name | no error |
| `nanoda` 0.4.17, a type checker for Lean 4 that is written in Rust and does not share code with Lean's kernel, on the export (`lean4export` 3.1.0) of the 51 statements of `Check.lean`, of `kstar_13` and `theorem2_complete` of `ExactKStar.lean`, and of everything they depend on, Mathlib included; the only axioms permitted were `propext`, `Classical.choice` and `Quot.sound` | 40483 declarations checked, no error |
| `con-ron --verified`, a second checker for the same export | 38859 declarations accepted |

As a control, a false theorem that had been compiled with the kernel switched off
(`debug.skipKernelTC`) was rejected by each of the three (1 December 2026). These tools are not part of
`build.sh`. With `LEAN_PATH` set to the compiled files, the calls were

```sh
leanchecker <Module>                 # one module per call
leanexport Theorem1 Theorem2 Theorem3 Theorem4 Theorem5 Remarks ExactKStar -- <the 53 names> > all.ndjson
nanoda_bin config.json               # the export file and the three permitted axioms
con-ron --verified all.ndjson
```

## Where each statement is

The paper calls the sets of runs of Theorems 4 and 5 *parts*. The comments in the Lean files use the same word; the names in the code keep the earlier word *class* (`theorem4_classes`, `SameClass`, `borderClass`, `two_classes_olh`, the file `Theorem5/TwoClasses.lean`) or *groups* (`GroupsOK`).

Theorem 1 of the paper is a table, and `theorem1` states it. `theorem1_four_dvd`, `theorem1_mod_twelve` and `theorem1_odd` are the bounds in residue classes that the paper gives after the table as consequences.

| Statement of the paper | Lean | Proof in |
|---|---|---|
| A design with n ≥ 2 runs has at most n − 1 columns (Section 3) | `cols_le_pred` | `Theorem1/SaturatedOdd.lean` |
| **Completion lemma** (Section 3), as the equation that the proof of Theorem 1 uses. Let n = 4M + r. A design with k ≤ 4M columns gives r + 4M − k rational numbers with S n = S (c₀² + … + c_(r−1)²) + (c_r² + …): the coefficients of the all-ones vector in the basis vectors that are not columns, those of the vectors of squared length S multiplied by S. For n = 4M + 3 and n − 2 columns: two orthogonal vectors g and g′ of ℚ³ with g · g = n and g′ · g′ = S | `completion_lemma`, `completion_lemma_pair` | `Theorem1/Completion.lean`, with `Theorem1/Cancellation.lean` |
| **Theorem 1**, the table: for n ≡ 0, 1, 3 (mod 4), the conditions that are necessary for a design with at least n − 1, n − 2 and n − 3 columns. A row k ≥ n − j is stated for a design with n − j columns (`exists_fewer`) | `theorem1` | Put together in `Theorem1.lean` from the cells. n ≡ 0 (mod 4): `Theorem1/FourDividesN.lean` and `Theorem1/SumOfTwoSquares.lean`. Odd n and n − 1 columns: `Theorem1/SaturatedOdd.lean` (the determinant of the columns and the all-ones vector) and `Theorem1/Saturated.lean` (the factor 3). The equations for odd n: `Theorem1/Equations.lean`. The parity test and the argument with three vectors of a plane: `Theorem1/Parity.lean`. The two cells with a prime p: `Theorem1/PrimeDividesN.lean`. The cell M ∈ Σ₂: `Theorem1/PrimeDividesNPlusOne.lean`. The cell n ≡ 3 (mod 8): `Theorem1/ThreeSquares.lean` |
| **Consequences** (Section 3), multiples of 4: k\*(n) ≤ n − 2 | `theorem1_four_dvd` | `Theorem1.lean`, from `theorem1` |
| … k\*(n) ≤ n − 3 for n ≡ 0 or 8 (mod 12) | `theorem1_mod_twelve` | `Theorem1/MultiplesOfFour.lean` |
| … the three equivalent forms of the condition that a number is a sum of two squares | `sum_of_two_squares_equivalent` | `Theorem1/SumOfTwoSquares.lean` |
| **Consequences**, odd n: the bounds in residue classes | `theorem1_odd` | The classes 7 (mod 8) and 13, 17, 21 (mod 24) are cells of the table. The classes 5 (mod 8) and 19 (mod 24) follow from the cells with a prime p, as in the paper: `Theorem1/Classes.lean` |
| **Proposition 1**: two circulant blocks with a border | `proposition1` | `Theorem2/Proposition1.lean` |
| **Theorem 2**, the upper bounds: k\*(13) ≤ 9, k\*(16) ≤ 14, k\*(28) ≤ 26, k\*(29) ≤ 26, k\*(33) ≤ 30, k\*(40) ≤ 38, k\*(52) ≤ 50, k\*(53) ≤ 50. The designs: `../designs/check_designs.py` | `theorem2_upper` | Theorem 1 |
| **Proposition 2** | `proposition2_levels`, `proposition2_inner_product` | `Theorem3/Latin.lean`, `Theorem3/Sum.lean` |
| **Theorem 3 (a)**: k\*(n) = n − 2 for n = 2^m, m ≥ 4 a power of 2 | `theorem3_a` | `Theorem3/Rule.lean`, with `Weights.lean`, `FieldModel.lean`, `Field.lean` |
| **Theorem 3 (b)**: n − 2 columns exist exactly when m is a power of 2 | `theorem3_b` | `Theorem3/PowersOfTwo.lean` |
| **Theorem 4**: the bound, the distances of a design whose runs split into parts, and the case of equality | `theorem4_bound`, `theorem4_classes`, `theorem4_equality` | `Theorem4/Bound.lean`, `Theorem4/Converse.lean` |
| **Corollary 1** | `corollary1`, `corollary1_sub_four` | `Theorem4/Converse.lean` |
| **Proposition 3**: the sum of the squares of μ_abc = Σ_i x_ia x_ib x_ic over all ordered triples of columns is the sum of the cubes of the inner products of the runs; it is at least k(2k − n)S³/n; equality exactly when no two runs are closer than 2kS/n. Written without fractions: 27 Σ μ_abc² ≥ k(2k − n) n²(n² − 1)³ | `proposition3_cubes`, `proposition3_bound`, `proposition3_equality` | `Theorem4/SecondOrder.lean` |
| **Proposition 4**: for (n² − 1)/3 = d h² with d squarefree, the squared distances 2S − d(z_i − z_j)² of a design with n − 2 columns; the two cases; 28 runs | `proposition4`, `proposition4_two_cases`, `proposition4_28` | `Theorem5/General.lean` |
| **Theorem 5**: every design with n − 2 columns has two parts when (n² − 1)/3 is squarefree; the bound of Theorem 4 is attained; the statement for integer arrays; the run sizes up to 400; 52 runs | `theorem5`, `theorem5_attains`, `theorem5_columns`, `theorem5_run_sizes`, `theorem5_52` | `Theorem5/TwoClasses.lean`: the case h = 1 of Proposition 4, where the z_i are ±1 |
| The runs as a shadow (Section 2): X Xᵀ · X Xᵀ = S · X Xᵀ and every row of X Xᵀ sums to zero, so the runs are the orthogonal projection of a regular simplex | `shadow_of_simplex` | `Theorem4/Shadow.lean` |
| The cell M ∈ Σ₂ of Theorem 1 in the form with one prime: if n ≡ 1 (mod 4) and a prime q ≡ 3 (mod 4) divides n + 1 and divides S to an odd power, then k\*(n) ≤ n − 4; for example k\*(125) ≤ 121 | `prime_divisor_bound`, `prime_divisor_125` | `Theorem1/PrimeDividesNPlusOne.lean` |
| The upper bounds of the table of `../designs/README.md`, with which Section 3 compares the best designs for 4 to 61 runs | `table_upper_bounds` | `Remarks.lean`: instances of Theorem 1 and, for 64 runs, of Theorem 3 (b) |
| Of the multiples of 4 up to 400, Theorem 1 allows n − 2 columns for 21 and excludes them for 79 (Section 3) | `allowed400_eq`, `allowed400_sum_of_two_squares`, `no_olh_upto_400` | `Remarks/UpTo400.lean` |
| Grid designs (Section 4.1): the equation between the small sequences; the congruence between the sequences, between the columns j and q + j, and the distance in these two columns. That the designs with 16, 28 and 40 runs are grid designs: `../programs/two_circulant/grid_family.py` | `grid_designs_equations`, `grid_designs_congruence`, `grid_designs_columns`, `grid_designs_distance` | `Theorem2/Grid.lean` |
| The other remarks: the completion lemma for rational matrices whose columns are mutually orthogonal, have squared length S and sum to zero (`rational_completion_lemma`), and for 4 dividing n such a matrix with n − 2 columns exists if and only if 3(n² − 1) is a sum of two squares (`rational_matrices_iff`, proved in `Theorem1/Rational.lean`); run sizes 12m + 4 (`remark_twelve_m_plus_four`); the border equation (`border_iff`, `border_levels`); two levels that are congruent modulo n + 1 are equal (`levels_modulo`); k\*(2^m) ≤ 2^m − 3 when m is not a power of 2 (`powers_of_two_upper`); a design of Proposition 1 with the border rows (u, r) and (r, −u) attains the bound of Theorem 4 (`circulant_blocks_border`, proved in `Theorem4/Border.lean`); the distances of the designs of Theorem 3 (`distances_theorem3_a`) | see `Remarks.lean` | `Theorem1/Completion.lean`, `Theorem1/Rational.lean`, `Remarks/Border.lean`, `Theorem2/Grid.lean`, `Theorem4/Border.lean`, `Theorem4/Rule.lean` |

## What each result takes from Mathlib

Beyond these parts of Mathlib, only the Lean kernel and the three standard axioms have to be trusted.

| Result | Lean statements | Taken from Mathlib |
|---|---|---|
| Theorem 1 and the completion lemma | `theorem1`, `completion_lemma`, `completion_lemma_pair`, `theorem1_four_dvd`, `theorem1_mod_twelve`, `theorem1_odd`, `sum_of_two_squares_equivalent` | Lagrange's four-square theorem, the theorem on sums of two squares, determinants, the law of quadratic reciprocity |
| Proposition 1 | `proposition1` | Lists and arithmetic |
| Theorem 2 | `theorem2_upper`: the upper bounds, which are those of Theorem 1. The eight designs are checked by `../designs/check_designs.py` | As for Theorem 1 |
| Proposition 2 | `proposition2_levels`, `proposition2_inner_product`. Linear independence is stated as the proof uses it: the map from the runs to the values of the m contrasts is injective | Nothing |
| Theorem 3 | `theorem3_a`, `theorem3_b`. The bilinear form on K is the dot product of the coordinates in the basis 1, τ, …, τ^(m−2) | The finite fields, the theorem on sums of two squares, and what Theorem 1 takes |
| Theorem 4, Corollary 1 and Proposition 3 | `theorem4_bound`, `theorem4_classes`, `theorem4_equality`, `corollary1`, `corollary1_sub_four`, `proposition3_cubes`, `proposition3_bound`, `proposition3_equality` | Sums and arithmetic |
| Theorem 5 and Proposition 4 | `theorem5`, `theorem5_attains`, `theorem5_columns`, `theorem5_run_sizes`, `theorem5_52`, `proposition4`, `proposition4_two_cases`, `proposition4_28`. The third is the statement for integer arrays that the remark after the proof describes | Determinants, squarefree numbers |
| The remarks | `Remarks.lean`: the cell M ∈ Σ₂ with one prime, the rational matrices, the upper bounds of the table of `../designs/README.md`, the run sizes up to 400 and the run sizes 12m + 4 (Section 3), the border equation and the grid designs (Section 4.1), the runs as a shadow (Section 2), the distances in the designs of Proposition 1 and of Theorem 3 (Section 5) | As above |

## How the proofs follow the paper

* **Theorem 1.** The statement is that of the paper: `theorem1` has the three columns of the table. The
  proof is the one of Section 3, in this form.
  * *The completion lemma* (`Theorem1/Completion.lean`) is proved for rational vectors that are mutually
    orthogonal, have squared length S and sum to zero (`completion_rat`), which is all that is used of a
    design. It uses Lagrange's four-square theorem (Mathlib), the quaternion vectors on blocks of four
    coordinates, and reflections. The basis of the paper is not built as a list of vectors: Lean works
    in the coordinates of the basis f₁, …, f_n (`lay`; the inner product becomes `wdot`), and there the
    reflections turn the columns onto coordinate vectors one at a time (`wcancelF`), which is the
    printed step in the other direction. The coordinates of the all-ones vector that are left are its
    coefficients in the basis vectors that are not columns. `completion_lemma` is the equation that
    this gives, and `completion_lemma_pair` the two vectors of ℚ³ for n ≡ 3 (mod 4) and n − 2 columns.
  * *The equations* are stated for integers, after the denominators are cleared: `law_of_four_dvd`
    (`Theorem1/FourDividesN.lean`), and `rep_two_cols`, `rep_three_cols`, `rep_three_squares` and
    `orth_pair` (`Theorem1/Equations.lean`).
  * *The parity test* is `parity_test` (`Theorem1/Parity.lean`), for integers x and y that are not both
    zero. That u is not a square modulo p is stated as: p divides a² − ub² only if it divides a and b.
  * *The cells.* n ≡ 0 (mod 4): the square modulo 8 and the theorem on sums of two squares from Mathlib.
    Odd n and n − 1 columns: the determinant, and the inner products of two runs; also that a design
    has at most n − 1 columns (`cols_le_pred`). The cell M ∈ Σ₂: the parity test with u = n and u = −1
    (`no_olh_three_of_not_sq_add_sq`). The cells with a prime p (`colsLe_prime_divides`): that −3 and 3
    are not squares modulo p is the law of quadratic reciprocity from Mathlib; for n ≡ 3 (mod 4) the
    argument with three vectors of a plane is `no_pair_of_prime`, where (a, b, c) is the vector product
    of the two vectors with the powers of p that divide all its entries taken out (`three_vectors`,
    `plane_identity`). The cell n ≡ 3 (mod 8): three squares modulo 8 (`no_three_squares`).
  * *The consequences* are `theorem1_four_dvd`, `theorem1_mod_twelve` and `theorem1_odd`.
* **Theorem 2.** Lean has Proposition 1 as a general statement and the upper bounds. The designs are
  not in Lean.
* **Theorem 3.** As in Section 4.2. (a): the orthogonality of the columns is checked contrast by
  contrast, without the matrices A and B of the printed proof, for a primitive element of the finite field from Mathlib; the columns u(g) and v(g) use the
  same m contrasts, and their independence is `digits_inj` in `Theorem3/Rule.lean`. The bound n − 2 is
  Theorem 1. (b): Theorem 1 and the theorem
  on sums of two squares; for 4 runs the design with 2 columns. That 3(4^m − 1) is not a sum of two
  squares when m is not a power of 2 is proved as printed, with the divisor 2^t − 1 for the odd part
  t of m (`not_sq_add_sq_of_not_pow_two` in `Theorem3/PowersOfTwo.lean`).
* **Theorem 4.** As in Section 5, in other notation: the formal proof works with the inner products
  b_ij = x_i · x_j = S(δ_ij − R_ij) and the squared distances t_ij = 2S(1 − L_ij) in place of R_ij and
  L_ij. Identity (2) of the paper is `far_identity` (`Theorem4/Converse.lean`); the bound
  (`exists_close_pair`) uses its two halves, the sum of the t_ij (`E_sum`) and a lower bound for the
  sum of their squares (`E_sq_sum`), with t_ij ≤ 2S (`E_le`). Proposition 3 as well: the first step
  of its proof is `T3_sq_sum`, and equation (4) is `cube_sum_sq`.
* **Theorem 5.** The proof is the one of Section 5. Proposition 4: the formal proof
  (`structure_of_array`) keeps a vector w with integer entries, shows first that (n − 1)A − |x_i|² is d
  times a square, and rescales w to z at the end; equation (5) of the paper is in `structure_of_array`, and
  the two cases are `gap_olh`.
* **The table of `../designs/README.md`** (`table_upper_bounds` in `Remarks.lean`). The upper bounds are those of
  Theorem 1 and, for 64 runs, of Theorem 3 (b).

Not in Lean, and checked by programs with exact integer arithmetic instead: every design
(`../designs/check_designs.py`; `../programs/rule/check_pow2_n4.py` for designs that the paper does not use); that the designs with 16, 28 and
40 runs are grid designs (`../programs/two_circulant/grid_family.py`); the distances between the runs
of the designs of Section 5 (`../programs/distances/distances.py`); the second-order correlations of
Section 4.1 (`../programs/second_order/second_order.py`); the projections and second-order correlations of
the design with 256 runs of Section 4.2 (`../programs/rule/sanity256.py`).

Not in Lean: the numbers of columns of published designs, and the values k\*(8) and k\*(9), which
are taken from the literature; Conjecture 1.

## The folders

| Folder | Files |
|---|---|
| `OLH/` | `Lists.lean`: sums and inner products of lists. `Entries.lean`: a design as a function of row and column. |
| `Theorem1/` | `Cancellation.lean` (inner products, reflections, the quaternion map), `Completion.lean` (the completion lemma, proved for rational vectors), `FourDividesN.lean`, `SumOfTwoSquares.lean`, `MultiplesOfFour.lean` (the column n ≡ 0 (mod 4)), `Equations.lean` (the equations for odd n), `Parity.lean` (the parity test and the argument with three vectors of a plane), `PrimeDividesN.lean` (the two cells with a prime p that divides n to an odd power), `PrimeDividesNPlusOne.lean` (the cell M ∈ Σ₂), `ThreeSquares.lean` (the cell n ≡ 3 (mod 8)), `Saturated.lean` (no n − 1 columns when 3 divides n), `SaturatedOdd.lean` (at most n − 1 columns; n − 1 columns for odd n), `Classes.lean` (the classes 5 (mod 8) and 19 (mod 24)), `OddRunSizes.lean` (the residue classes for odd n as one bound, which gives the bounds of the table of `../designs/README.md` for the odd run sizes other than 9, 11, 33, 35 and 51), `Rational.lean` (the converse for rational vectors), `Criterion.lean` (remarks on the condition for multiples of 4), `PrimeDividesNMinusOne.lean` (not used by the paper: a descent for `TighterBounds.lean`) |
| `Theorem2/` | `Proposition1.lean` (Proposition 1, and the runs of a circulant block for `Theorem4/Border.lean`), `Grid.lean` (the grid designs, for `Remarks.lean`) |
| `Theorem3/` | `Sum.lean`, `Latin.lean` (Proposition 2), `Weights.lean`, `Rule.lean`, `FieldModel.lean`, `Field.lean` (Theorem 3 (a)), `PowersOfTwo.lean` (Theorem 3 (b)) |
| `Theorem4/` | `Groups.lean`, `Bound.lean`, `Converse.lean` (Theorem 4 and Corollary 1), `SecondOrder.lean` (Proposition 3), `Rule.lean` (the designs of Theorem 3 attain the bound), `Border.lean` (the designs of Proposition 1 with the border of two rows attain the bound), `Shadow.lean` (the runs as a shadow) |
| `Theorem5/` | `General.lean` (Proposition 4), `TwoClasses.lean` (Theorem 5, from Proposition 4) |
| `Remarks/` | `UpTo400.lean`, `Border.lean` |

Earlier versions of this folder had more: second proofs, statements that the paper no longer has and the
designs as tables, until 7 December 2026 the growth theorem with its four lemmas (then Theorem 4; the
theorems on the distances between runs were Theorems 5 and 6), and until 11 December 2026 a longer proof
of Theorem 1 (a reduction lemma with added coordinates, and a descent for each residue class) and a
proof of Theorem 3 (b) that halved m. They are in the history of the repository;
`../README.md` names the commits.
