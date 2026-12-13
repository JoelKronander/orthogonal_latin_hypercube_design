# Lean proofs

The proofs of the paper are checked in Lean: every theorem and proposition is stated here and has one
proof, with two exceptions. The designs of Theorem 2 are tables and are checked by a program, so Lean
has the upper bounds of that theorem. And Theorem 3 (a) is proved here for an earlier form of the rule
than the one that the paper prints ("Theorem 3 and the pairing form" below). The formal proofs follow
the printed ones ("How the proofs follow the paper" below), and the completion lemma of Section 3 is
stated here too. The statements of the paper are in seven files, named after it. Two more files have
statements that the paper mentions and does not print, and two have statements that are not in the
paper at all:

| File | What it states |
|---|---|
| `OLH.lean` | The definitions: `IsOLH n k D` (the list of rows `D` is an orthogonal Latin hypercube with n runs and k columns, in the integer scaling of Section 2), `HasOLH n k` (one exists), `ColsLe n k` (no design with n runs has more than k columns) and `KStar n k` (k\*(n) = k). |
| `Theorem1.lean` | Section 3: Theorem 1 (the upper bound for multiples of 4) and the completion lemma |
| `Theorem2.lean` | Theorem 2 (exact values) and Proposition 1 |
| `Theorem3.lean` | Theorem 3 (powers of two) and Proposition 2 |
| `Theorem4.lean` | Theorem 4 (distances between runs) |
| `Theorem5.lean` | Proposition 3 (designs with n − 2 columns) and Theorem 5 (they have two parts when (n² − 1)/3 is squarefree) |
| `Remarks.lean` | The other general statements of the paper that are checked: the remarks after the theorems. Also statements about designs of the repository that the paper does not print: the upper bounds of the table of `../designs/README.md`, the grid designs, and the distances in the design that Lean builds for Theorem 3 (a) |
| `OddBounds.lean` | Mentioned in the paper (Section 4.1 and Appendix B), not printed: the upper bounds for odd run sizes. k\*(n) ≤ n − 3 for n ≡ 5 (mod 8) (`five_mod_eight_bound`), k\*(13) ≤ 9 (`thirteen_runs_bound`), k\*(33) ≤ 30 (`thirty_three_runs_bound`), and with them the four bounds k\*(13) ≤ 9, k\*(29) ≤ 26, k\*(33) ≤ 30, k\*(53) ≤ 50 behind the exact values that Section 4.1 mentions (`four_odd_run_sizes`). Until 12 December 2026 these three proofs were printed in Section 3. Then the conditions for every odd run size that the completion lemma gives: for n ≡ 1 and n ≡ 3 (mod 4), a condition that is necessary for a design with at least n − 1, n − 2 or n − 3 columns (`odd_table`), the bounds in residue classes that follow (`odd_classes`), the completion lemma for n ≡ 3 (mod 4) and n − 2 columns (`completion_lemma_pair`), and the bound from one prime that divides n + 1 (`prime_divisor_bound`, for example k\*(125) ≤ 121). Until 11 December 2026 this table was Theorem 1 of the paper. The file itself says where each proof is |
| `FurtherDistances.lean` | Mentioned in the paper (Section 5, after the proof of Theorem 4, and Appendix B), not printed: if n is even and 2(n − k) does not divide n, every OLH(n, k) has two runs at squared distance less than 2kS/n (`distance_corollary`, `distance_corollary_sub_four`); and the sum of the squares of μ_abc = Σ_i x_ia x_ib x_ic over all ordered triples of columns is at least k(2k − n)S³/n, with equality exactly when no two runs are closer than 2kS/n (`second_order_cubes`, `second_order_bound`, `second_order_equality`). Until 12 December 2026 these were Corollary 1 and Proposition 3 of the paper |
| `TighterBounds.lean` | Upper bounds that are not in the paper: the prime 3 in the place of the prime p of the table of `OddBounds.lean` (`colsLe_one_mod_four_three`, `colsLe_three_mod_four_three`); primes q ≡ 3 (mod 4) dividing n − 1 (`colsLe_three_mod_four_sub_prime`, e.g. `bound_419`, `bound_507`, `bound_659`; with it, `Theorem1.lean`, `OddBounds.lean` and `prime_divisor_bound`, the bounds in Lean equal the bound of rational quadratic forms at every run size up to 5000, which is a computation, `../programs/upper_bounds/rational_bound.py`, and not a theorem); k\*(n) ≤ n − 4 for n ≡ 1 (mod 4) with an even power of 3 (`colsLe_one_mod_four_three_even`, e.g. `bound_153`, `bound_369`); the 3-adic integral complement obstruction (`colsLe_three_adic_integral`, e.g. `bound_9`, `bound_81`, `bound_99`); and concrete bounds up to 200 plus 369, 419, 507 and 659. Checked with `lake env lean CheckTighter.lean`. |
| `ExactKStar.lean` | Complete machine-checked `KStar n k` (`HasOLH n k ∧ ColsLe n k`) theorems (zero `sorry`, zero `native_decide`, standard 3 axioms only): both infinite families `kstar_two_mod_four` (`k*(4m+2) = 1`) and `kstar_pow_two_pow_two` (`k*(2^(2^m)) = 2^(2^m) − 2`), small values `kstar_2, kstar_3, kstar_4, kstar_5, kstar_7`, the newly settled `kstar_13` (`k*(13) = 9`), the four values of Theorem 2 and the four values for odd run sizes that Section 4.1 mentions (`theorem2_complete`: `13` from its table, `16, 28, 29, 33, 40, 52, 53` via `proposition1`), `kstar_256`, plus kernel-checked `HasOLH` lower-bound witnesses for the four C++-verified values `8, 9, 11, 12`. Checked with `lake env lean CheckKStar.lean`. |

`Examples.lean` applies the theorems at concrete run sizes, for example k\*(4) = 2, k\*(16) = 14 and
k\*(256) = 254, no design with 8 runs and 6 columns and none with 64 runs and 62 columns. It shows that the hypotheses of the theorems can be met; no other file uses it.

Each of these files is short: it restates the result in the words of the paper and proves it in one
line from the folder of the same name. To read what is proved, read these files; to read a proof, open
the folder.

Lean has the proofs and no designs. A design is a finite table, and a program checks it against the
definition with exact integer arithmetic: `../designs/check_designs.py` for every design file, among them
the four designs of Theorem 2. So for Theorem 2 Lean has the upper bounds (`theorem2_upper`) and the
program has the designs. (`ExactKStar.lean`, which is not used by the paper, has them as Lean terms as
well.) The only table in the seven files of the paper is the design with 4 runs and 2 columns, which the
proof of Theorem 3 (b) needs. What the paper says about single designs (the distances between their
runs) is checked by the programs in `../programs`.

## Theorem 3 and the pairing form

Section 4.2 of the paper prints the rule in the pairing form: the columns U_j and V_j are built from the
contrasts C_j and D_j by replacing pairs of columns. Lean proves Theorem 3 (b), and for part (a) it
proves that an orthogonal Latin hypercube with n − 2 columns exists when n = 2^m and m is a power of 2
(`theorem3_a` for m ≥ 4, and `theorem3_b` for every m ≥ 2). It builds that design by the form of the
rule that the paper printed until 12 December 2026, in which the weights are the coefficients of two
polynomials p and q (`Theorem3/Weights.lean`, `Theorem3/Rule.lean`). For the same g = τ^j the two forms
put their weights on the same m contrasts, so the independence of the contrasts is the same statement in
both. For 16 runs the two forms give the same 14 columns; for 256 runs the weights differ and the two
forms give different columns. So the proof
of orthogonality by pairing, which is the one printed, is not in Lean. The program
`../programs/rule/pairing_rule.py` builds the designs of the pairing form for 4, 16 and 256 runs and
checks them against the definition, and it checks a sample of columns for 65536 runs.

## Building

```sh
./build.sh
```

This needs [elan](https://github.com/leanprover/elan). It runs `lake exe cache get` (Lean 4.36.0,
Mathlib v4.36.0 and its prebuilt cache, about 6 GB), then `lake build`, then
`lake env lean Check.lean > check_output.txt`. After the download the build takes a few minutes on
two cores and needs about 4 GB of memory.

`Check.lean` prints the 55 statements of these files, each with the axioms it depends on: the 41 of
`Theorem1.lean` to `Theorem5.lean` and `Remarks.lean` in the order of the paper, then the 9 of
`OddBounds.lean` and the 5 of `FurtherDistances.lean`. `check_output.txt` is its output from our build; after yours, `git diff check_output.txt`
should show nothing. No theorem depends on an axiom other than the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No file contains `sorry` or `native_decide`.

## Independent checks

`check_output.txt` comes from a build that compiled the files one at a time with `lean -o`, in the order
of their imports, which is the compilation that `lake build` runs. On 12 December 2026 the compiled files
of that build were checked three more times (Lean 4.36.0, Mathlib v4.36.0):

| Check | Result |
|---|---|
| `leanchecker`, which replays the declarations of a compiled module through the Lean kernel: one call for each of the 52 modules (`Examples.lean`, `TighterBounds.lean` and `ExactKStar.lean` included, `Check.lean`, `CheckTighter.lean` and `CheckKStar.lean` not). The seven files that have a folder of the same name (`OLH.lean`, `Theorem1.lean` to `Theorem5.lean`, `Remarks.lean`) were replayed from a copy of the compiled file under another name, because the tool stops with a segmentation fault when it is called with such a name | no error |
| `nanoda` 0.4.17, a type checker for Lean 4 that is written in Rust and does not share code with Lean's kernel, on the export (`lean4export` 3.1.0) of the 55 statements of `Check.lean`, of `kstar_13` and `theorem2_complete` of `ExactKStar.lean`, and of everything they depend on, Mathlib included; the only axioms permitted were `propext`, `Classical.choice` and `Quot.sound` | 40520 declarations checked, no error |
| `con-ron --verified`, a second checker for the same export | 38896 declarations accepted |

As a control, a false theorem that had been compiled with the kernel switched off
(`debug.skipKernelTC`) was rejected by each of the three (1 December 2026). These tools are not part of
`build.sh`. With `LEAN_PATH` set to the compiled files, the calls were

```sh
leanchecker <Module>                 # one module per call
leanexport Theorem1 Theorem2 Theorem3 Theorem4 Theorem5 Remarks OddBounds FurtherDistances ExactKStar -- <the 57 names> > all.ndjson
nanoda_bin config.json               # the export file and the three permitted axioms
con-ron --verified all.ndjson
```

## Where each statement is

The paper calls the sets of runs of Theorems 4 and 5 *parts*. The comments in the Lean files use the same word; the names in the code keep the earlier word *class* (`theorem4_classes`, `SameClass`, `borderClass`, `two_classes_olh`, the file `Theorem5/TwoClasses.lean`) or *groups* (`GroupsOK`).

Section 3 of the paper has Theorem 1 and the completion lemma; `Theorem1.lean` states them.

| Statement of the paper | Lean | Proof in |
|---|---|---|
| A design with n ≥ 2 runs has at most n − 1 columns (Section 3) | `cols_le_pred` | `Theorem1/SaturatedOdd.lean` |
| **Completion lemma** (Section 3), as the equation that the proofs use. Let n = 4M + r. A design with k ≤ 4M columns gives r + 4M − k rational numbers with S n = S (c₀² + … + c_(r−1)²) + (c_r² + …): the coefficients of the all-ones vector in the basis vectors that are not columns, those of the vectors of squared length S multiplied by S. The paper prints it for r = 0: the squares of the n − k coefficients then add up to n/S | `completion_lemma` | `Theorem1/Completion.lean`, with `Theorem1/Cancellation.lean` |
| **Theorem 1**: if 4 divides n, then k\*(n) ≤ n − 2, and a design with n − 2 columns can exist only if 3(n² − 1) is a sum of two squares | `theorem1` | `Theorem1/FourDividesN.lean`, `Theorem1/SumOfTwoSquares.lean` |
| Which multiples of 4 allow n − 2 columns (Section 3): k\*(n) ≤ n − 3 for n ≡ 0 or 8 (mod 12) | `theorem1_mod_twelve` | `Theorem1/MultiplesOfFour.lean` |
| … the three equivalent forms of the condition that a number is a sum of two squares | `sum_of_two_squares_equivalent` | `Theorem1/SumOfTwoSquares.lean` |
| **Proposition 1**: two circulant blocks with a border | `proposition1` | `Theorem2/Proposition1.lean` |
| **Theorem 2**, the upper bounds: k\*(16) ≤ 14, k\*(28) ≤ 26, k\*(40) ≤ 38, k\*(52) ≤ 50. The designs: `../designs/check_designs.py` | `theorem2_upper` | `Theorem1.lean`: Theorem 1 |
| **Proposition 2** | `proposition2_levels`, `proposition2_inner_product` | `Theorem3/Latin.lean`, `Theorem3/Sum.lean` |
| **Theorem 3 (a)**: k\*(n) = n − 2 for n = 2^m, m a power of 2. Lean: for m ≥ 4, with the design of the earlier form of the rule ("Theorem 3 and the pairing form" above); 4 runs are in `theorem3_b` and `theorem1` | `theorem3_a` | `Theorem3/Rule.lean`, with `Weights.lean`, `FieldModel.lean`, `Field.lean` |
| **Theorem 3 (b)**: n − 2 columns exist exactly when m is a power of 2 | `theorem3_b` | `Theorem3/PowersOfTwo.lean` |
| **Theorem 4**: the bound, the distances of a design whose runs split into parts, and the case of equality | `theorem4_bound`, `theorem4_classes`, `theorem4_equality` | `Theorem4/Bound.lean`, `Theorem4/Converse.lean` |
| **Proposition 3**: for (n² − 1)/3 = d h² with d squarefree, the squared distances 2S − d(z_i − z_j)² of a design with n − 2 columns; the two cases; 28 runs | `proposition3`, `proposition3_two_cases`, `proposition3_28` | `Theorem5/General.lean` |
| **Theorem 5**: every design with n − 2 columns has two parts when (n² − 1)/3 is squarefree; the bound of Theorem 4 is attained; the statement for integer arrays; the run sizes up to 400; 52 runs | `theorem5`, `theorem5_attains`, `theorem5_columns`, `theorem5_run_sizes`, `theorem5_52` | `Theorem5/TwoClasses.lean`: the case h = 1 of Proposition 3, where the z_i are ±1 |
| The runs as a shadow (Section 5): X Xᵀ · X Xᵀ = S · X Xᵀ and every row of X Xᵀ sums to zero, so the runs are the orthogonal projection of a regular simplex | `shadow_of_simplex` | `Theorem4/Shadow.lean` |
| The upper bounds of the table of `../designs/README.md`, for 4 to 61 runs and for 64, 128, 256 and 512 runs (not in the paper) | `table_upper_bounds` | `Remarks.lean`: instances of Theorem 1, of `OddBounds.lean` and, for 64 runs, of Theorem 3 (b) |
| Of the multiples of 4 up to 400, Theorem 1 allows n − 2 columns for 21 and excludes them for 79 (Section 3) | `allowed400_eq`, `allowed400_sum_of_two_squares`, `no_olh_upto_400` | `Remarks/UpTo400.lean` |
| Grid designs (not in the paper): the equation between the small sequences; the congruence between the sequences, between the columns j and q + j, and the distance in these two columns. That the designs with 16, 28 and 40 runs are grid designs: `../programs/two_circulant/grid_family.py` | `grid_designs_equations`, `grid_designs_congruence`, `grid_designs_columns`, `grid_designs_distance` | `Theorem2/Grid.lean` |
| The other remarks: the completion lemma for rational matrices whose columns are mutually orthogonal, have squared length S and sum to zero (`rational_completion_lemma`), and for 4 dividing n such a matrix with n − 2 columns exists if and only if 3(n² − 1) is a sum of two squares (`rational_matrices_iff`, proved in `Theorem1/Rational.lean`); run sizes 12m + 4 (`remark_twelve_m_plus_four`); the border equation (`border_iff`, `border_levels`); two levels that are congruent modulo n + 1 are equal (`levels_modulo`, for the grid designs); k\*(2^m) ≤ 2^m − 3 when m is not a power of 2 (`powers_of_two_upper`); a design of Proposition 1 with the border rows (u, r) and (r, −u) attains the bound of Theorem 4 (`circulant_blocks_border`, proved in `Theorem4/Border.lean`); the distances of the design that Lean builds for Theorem 3 (a) (`distances_theorem3_a`; for the pairing form the paper has the argument in two lines, and `../programs/rule/pairing_rule.py` checks the distances for 4, 16 and 256 runs) | see `Remarks.lean` | `Theorem1/Completion.lean`, `Theorem1/Rational.lean`, `Remarks/Border.lean`, `Theorem2/Grid.lean`, `Theorem4/Border.lean`, `Theorem4/Rule.lean` |

Mentioned in the paper and not printed:

| Statement | Lean | Proof in |
|---|---|---|
| The upper bounds for the four odd run sizes of Section 4.1: k\*(13) ≤ 9, k\*(29) ≤ 26, k\*(33) ≤ 30, k\*(53) ≤ 50 | `four_odd_run_sizes`, from `thirteen_runs_bound`, `five_mod_eight_bound`, `thirty_three_runs_bound` (`OddBounds.lean`) | `Theorem1/OddCases.lean`, from the equations of `Theorem1/Equations.lean` |
| If n is even and 2(n − k) does not divide n, every OLH(n, k) has two runs at squared distance less than 2kS/n (Section 5) | `distance_corollary`, `distance_corollary_sub_four` (`FurtherDistances.lean`) | `Theorem4/Converse.lean` |
| The sum of the squares of μ_abc = Σ_i x_ia x_ib x_ic over all ordered triples of columns is the sum of the cubes of the inner products of the runs; it is at least k(2k − n)S³/n; equality exactly when no two runs are closer than 2kS/n (Section 5). Written without fractions: 27 Σ μ_abc² ≥ k(2k − n) n²(n² − 1)³ | `second_order_cubes`, `second_order_bound`, `second_order_equality` (`FurtherDistances.lean`) | `Theorem4/SecondOrder.lean` |

## What each result takes from Mathlib

Beyond these parts of Mathlib, only the Lean kernel and the three standard axioms have to be trusted.

| Result | Lean statements | Taken from Mathlib |
|---|---|---|
| Section 3 | `theorem1`, `completion_lemma`, `theorem1_mod_twelve`, `sum_of_two_squares_equivalent`, `cols_le_pred` | Lagrange's four-square theorem, the theorem on sums of two squares; determinants for `cols_le_pred` |
| Proposition 1 | `proposition1` | Lists and arithmetic |
| Theorem 2 | `theorem2_upper`: the upper bounds, which are those of Theorem 1. The four designs are checked by `../designs/check_designs.py` | As for Section 3 |
| Proposition 2 | `proposition2_levels`, and `proposition2_inner_product` for the inner product of two such columns, which the paper no longer states. Linear independence is stated as the proof uses it: the map from the runs to the values of the m contrasts is injective | Nothing |
| Theorem 3 | `theorem3_a`, `theorem3_b`. The bilinear form on K is the dot product of the coordinates in the basis 1, τ, …, τ^(m−2); another form only reorders the runs | The finite fields, the theorem on sums of two squares, and what Theorem 1 takes |
| Theorem 4 | `theorem4_bound`, `theorem4_classes`, `theorem4_equality` | Sums and arithmetic |
| Theorem 5 and Proposition 3 | `theorem5`, `theorem5_attains`, `theorem5_columns`, `theorem5_run_sizes`, `theorem5_52`, `proposition3`, `proposition3_two_cases`, `proposition3_28`. The third is the statement for integer arrays: the proof uses of a design only that its entries are odd integers, that its columns are mutually orthogonal, have the same squared length S and sum to zero, that the number of columns is even and two less than the number of runs, and that S/n is odd and squarefree | Determinants, squarefree numbers |
| The remarks | `Remarks.lean`: the rational matrices, the upper bounds of the table of `../designs/README.md`, the run sizes up to 400 and the run sizes 12m + 4 (Section 3), the border equation (Section 4.1), the grid designs (not in the paper), the runs as a shadow and the distances in the designs of Proposition 1 (Section 5), the distances in the design that Lean builds for Theorem 3 (a) | As above |

## How the proofs follow the paper

* **Section 3.** The statements are those of the paper, and the proofs are the printed ones, in this
  form.
  * *The completion lemma* (`Theorem1/Completion.lean`) is proved for rational vectors that are mutually
    orthogonal, have squared length S and sum to zero (`completion_rat`), which is all that is used of a
    design. It uses Lagrange's four-square theorem (Mathlib), four mutually orthogonal vectors of
    squared length S on every block of four coordinates, and reflections. The basis of the paper is
    not built as a list of vectors: Lean works in the coordinates of the basis f₁, …, f_n (`lay`; the
    inner product becomes `wdot`), and there the reflections turn the columns onto coordinate vectors
    one at a time (`wcancelF`), which is the printed step in the other direction. The coordinates of
    the all-ones vector that are left are its coefficients in the basis vectors that are not columns.
    `completion_lemma` is the equation that this gives.
  * *Theorem 1* (`theorem1`): the equation with r = 0, which is the printed lemma, the squares modulo 8 for n − 1 columns, and the
    theorem on sums of two squares from Mathlib for n − 2 columns (`law_of_four_dvd` in
    `Theorem1/FourDividesN.lean`, `Theorem1/SumOfTwoSquares.lean`).
  * *Odd run sizes* (`OddBounds.lean`, not printed; `Theorem1/OddCases.lean`): the lemma with r = 1 gives
    n w² = t² + S(x² + y²) for integers, after the denominators are cleared (`rep_two_cols`,
    `rep_three_cols` in `Theorem1/Equations.lean`), and the three bounds follow from the squares modulo
    8 and 4, modulo 7 and modulo 3. The integers are not taken without a common factor: when the prime
    divides all of them, Lean divides by it and goes on with the smaller solution (`no_rep_five`,
    `no_rep_thirteen`, `no_rep_thirty_three`, each an induction on the absolute value of w).
  * That a design has at most n − 1 columns (`cols_le_pred`) is proved with a determinant
    (`Theorem1/SaturatedOdd.lean`).
* **Theorem 2.** Lean has Proposition 1 as a general statement and the upper bounds. The designs are
  not in Lean.
* **Theorem 3.** (a): Lean builds the design by the earlier form of the rule, with the polynomials p and
  q, and not by the pairing form that Section 4.2 prints ("Theorem 3 and the pairing form" above). The
  orthogonality of the columns is checked contrast by contrast, for a primitive element of the finite
  field from Mathlib; the columns u(g) and v(g) use the same m contrasts as the columns U_j and V_j of
  the paper with g = τ^j, and their independence is `digits_inj` in `Theorem3/Rule.lean`, which is the
  last paragraph of the printed proof. The bound n − 2 is Theorem 1. (b): Theorem 1 and the theorem on
  sums of two squares; for 4 runs the design with 2 columns. That 3(4^m − 1) is not a sum of two
  squares when m is not a power of 2 is proved as printed, with the divisor 2^t − 1 for the odd part
  t of m (`not_sq_add_sq_of_not_pow_two` in `Theorem3/PowersOfTwo.lean`).
* **Theorem 4.** As in Section 5, in other notation: the formal proof works with the inner products
  b_ij = x_i · x_j = S(δ_ij − R_ij) and the squared distances t_ij = 2S(1 − L_ij) in place of R_ij and
  L_ij. Identity (2) of the paper is `far_identity` (`Theorem4/Converse.lean`); the bound
  (`exists_close_pair`) uses its two halves, the sum of the t_ij (`E_sum`) and a lower bound for the
  sum of their squares (`E_sq_sum`), with t_ij ≤ 2S (`E_le`). The second-order bound of
  `FurtherDistances.lean` is proved in the same notation: its first step is `T3_sq_sum`, and the
  identity behind it is `cube_sum_sq`.
* **Theorem 5.** The proof is the one of Section 5. Proposition 3: the formal proof
  (`structure_of_array`) keeps a vector w with integer entries, shows first that (n − 1)A − |x_i|² is d
  times a square, and rescales w to z at the end; equation (4) of the paper is in `structure_of_array`, and
  the two cases are `gap_olh`.
* **The table of `../designs/README.md`** (`table_upper_bounds` in `Remarks.lean`). The upper bounds are those of
  Theorem 1, of `OddBounds.lean` for odd run sizes and, for 64 runs, of Theorem 3 (b).

Not in Lean, and checked by programs with exact integer arithmetic instead: every design
(`../designs/check_designs.py`; `../programs/rule/check_pow2_n4.py` for designs that the paper does not
use); the designs of the pairing form of Section 4.2 for 4, 16 and 256 runs
(`../programs/rule/pairing_rule.py`); the distances between the runs of the designs of Section 5
(`../programs/distances/distances.py`). Programs for statements that the paper no longer makes are still
in `../programs`: that the designs with 16, 28 and 40 runs are grid designs
(`two_circulant/grid_family.py`), and the second-order correlations and projections of single designs
(`second_order/second_order.py`, `rule/sanity256.py`).

Not in Lean: the numbers of columns of published designs, and the values k\*(8) and k\*(9), which
are taken from the literature; Conjecture 1.

## The folders

| Folder | Files |
|---|---|
| `OLH/` | `Lists.lean`: sums and inner products of lists. `Entries.lean`: a design as a function of row and column. |
| `Theorem1/` | For Section 3 of the paper: `Cancellation.lean` (inner products, reflections, the four vectors on a block of coordinates), `Completion.lean` (the completion lemma, proved for rational vectors), `FourDividesN.lean`, `SumOfTwoSquares.lean`, `MultiplesOfFour.lean` (Theorem 1 and the classes modulo 12), `Equations.lean` (the equations for odd n), `Rational.lean` (the converse for rational vectors), `Criterion.lean` (remarks on the condition of Theorem 1), `SaturatedOdd.lean` (at most n − 1 columns). For `OddBounds.lean`, not printed in the paper: `OddCases.lean` (n ≡ 5 (mod 8), 13 runs, 33 runs), `Parity.lean` (the parity test and an argument with three vectors of a plane), `PrimeDividesN.lean`, `PrimeDividesNPlusOne.lean`, `ThreeSquares.lean`, `Saturated.lean` and the rest of `SaturatedOdd.lean` (n − 1 columns for odd n), `Classes.lean` (the class 19 (mod 24)), `OddRunSizes.lean` (the residue classes for odd n as one bound, which gives the bounds of the table of `../designs/README.md` for the odd run sizes other than 9, 11, 33, 35 and 51). For `TighterBounds.lean`: `PrimeDividesNMinusOne.lean` |
| `Theorem2/` | `Proposition1.lean` (Proposition 1, and the runs of a circulant block for `Theorem4/Border.lean`), `Grid.lean` (the grid designs, for `Remarks.lean`) |
| `Theorem3/` | `Sum.lean`, `Latin.lean` (Proposition 2), `Weights.lean`, `Rule.lean`, `FieldModel.lean`, `Field.lean` (Theorem 3 (a)), `PowersOfTwo.lean` (Theorem 3 (b)) |
| `Theorem4/` | `Groups.lean`, `Bound.lean`, `Converse.lean` (Theorem 4, and the corollary of `FurtherDistances.lean`), `SecondOrder.lean` (the second-order bound of `FurtherDistances.lean`), `Rule.lean` (the design that Lean builds for Theorem 3 (a) attains the bound), `Border.lean` (the designs of Proposition 1 with the border of two rows attain the bound), `Shadow.lean` (the runs as a shadow) |
| `Theorem5/` | `General.lean` (Proposition 3), `TwoClasses.lean` (Theorem 5, from Proposition 3) |
| `Remarks/` | `UpTo400.lean`, `Border.lean` |

Earlier versions of this folder had more: second proofs, statements that the paper no longer has and the
designs as tables, until 7 December 2026 the growth theorem with its four lemmas (then Theorem 4; the
theorems on the distances between runs were Theorems 5 and 6), and until 11 December 2026 a longer proof
of the upper bounds (a reduction lemma with added coordinates, and a descent for each residue class) and
a proof of Theorem 3 (b) that halved m. They are in the history of the repository. Until 11 December
2026 Theorem 1 of the paper was a table with conditions for odd n as well, and until 12 December 2026
the paper printed three bounds for odd run sizes, a corollary and a proposition on second-order effects
after Theorem 4, and the rule of Section 4.2 in the form with two polynomials. The odd bounds are now in
`OddBounds.lean` and the two statements in `FurtherDistances.lean`, with the same proofs; the proposition
on the distances with n − 2 columns, then Proposition 4, is Proposition 3.
