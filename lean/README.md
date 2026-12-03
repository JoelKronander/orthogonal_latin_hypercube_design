# Lean proofs

The proofs of the paper are checked in Lean: every theorem, proposition, lemma and corollary is stated
here and has one proof, with one exception. The designs of Theorem 2 are tables and are checked by a
program, so Lean has the upper bounds of that theorem. The statements are in nine files, named after
the paper:

| File | What it states |
|---|---|
| `OLH.lean` | The definitions: `IsOLH n k D` (the list of rows `D` is an orthogonal Latin hypercube with n runs and k columns, in the integer scaling of Section 2), `HasOLH n k` (one exists), `ColsLe n k` (no design with n runs has more than k columns) and `KStar n k` (k\*(n) = k). |
| `Theorem1.lean` | Theorem 1 (upper bounds) and the reduction lemma |
| `Theorem2.lean` | Theorem 2 (exact values from circulant blocks) and Proposition 1 |
| `Theorem3.lean` | Theorem 3 (powers of two) and Proposition 2 |
| `Theorem4.lean` | Theorem 4 (growth) and Lemmas 1 to 4 |
| `Theorem5.lean` | Theorem 5 (distances between runs) and Corollary 1 |
| `Theorem6.lean` | Theorem 6 (designs with n − 2 columns have two classes) |
| `Remarks.lean` | The other general statements of the paper that are checked: the remarks after the theorems |
| `Further.lean` | Statements that the paper does not use: four circulant blocks, the table of `../designs/README.md`, and remarks of earlier versions of the paper |

`Examples.lean` applies the theorems at concrete run sizes, for example k\*(4) = 2, k\*(16) = 14 and
k\*(256) = 254, no design with 8 runs and 6 columns, none with 64 runs and 62 columns, and a design with
484 runs and 11 columns. It shows that the hypotheses of the theorems can be met; no other file uses it.

Each of these files is short: it restates the result in the words of the paper and proves it in one
line from the folder of the same name. To read what is proved, read these files; to read a proof, open
the folder.

Lean has the proofs and no designs. A design is a finite table, and a program checks it against the
definition with exact integer arithmetic: `../designs/check_designs.py` for every design file, among them
the five designs of Theorem 2. So for Theorem 2 Lean has the upper bounds (`theorem2_upper`) and the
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

`Check.lean` prints the statement of each of the 56 theorems of the nine files above and the axioms it
depends on: the 50 statements of the paper first, then the 6 of `Further.lean`. `check_output.txt` is its output from our build; after yours, `git diff check_output.txt`
should show nothing. No theorem depends on an axiom other than the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No file contains `sorry` or `native_decide`.

## Independent checks

`check_output.txt` comes from a build that compiled the files one at a time with `lean -o`, in the order
of their imports, which is the compilation that `lake build` runs. On 2 December 2026 the compiled files
of that build were checked three more times (Lean 4.36.0, Mathlib v4.36.0):

| Check | Result |
|---|---|
| `leanchecker`, which replays the declarations of a compiled module through the Lean kernel: one call for each of the 59 modules (`Examples.lean` included, `Check.lean` not) | no error |
| `nanoda` 0.4.17, a type checker for Lean 4 that is written in Rust and does not share code with Lean's kernel, on the export (`lean4export` 3.1.0) of the 56 statements of `Check.lean` and of everything they depend on, Mathlib included; the only axioms permitted were `propext`, `Classical.choice` and `Quot.sound` | 72595 declarations checked, no error |
| `con-ron --verified`, a second checker for the same export | 70061 declarations accepted |

As a control, a false theorem that had been compiled with the kernel switched off
(`debug.skipKernelTC`) was rejected by each of the three (1 December 2026). These tools are not part of
`build.sh`. With `LEAN_PATH` set to the compiled files, the calls were

```sh
leanchecker <Module>                 # one module per call
leanexport Theorem1 Theorem2 Theorem3 Theorem4 Theorem5 Theorem6 Remarks Further -- <the 56 names> > all.ndjson
nanoda_bin config.json               # the export file and the three permitted axioms
con-ron --verified all.ndjson
```

## Where each statement is

| Statement of the paper | Lean | Proof in |
|---|---|---|
| A design with n ≥ 2 runs has at most n − 1 columns (Section 3) | `cols_le_pred` | `Theorem1/SaturatedOdd.lean` |
| **Reduction lemma** (Section 3) | `reduction_lemma` | `Theorem1/Reduction.lean`, with `Theorem1/Cancellation.lean` |
| **Theorem 1 (a)**: if 4 divides n, then k\*(n) ≤ n − 2 | `theorem1_a` | `Theorem1/Saturated.lean` |
| … and a design with n − 2 columns exists only if 3(n² − 1) is a sum of two squares | `theorem1_a_sum_of_two_squares` | `Theorem1/Reduction.lean` (the reduction lemma with r = 0: Lagrange's four squares and reflections) and `Theorem1/SumOfTwoSquares.lean` |
| … the three equivalent forms of this condition | `theorem1_a_equivalent` | `Theorem1/SumOfTwoSquares.lean` |
| … k\*(n) ≤ n − 3 for n ≡ 0 or 8 (mod 12) | `theorem1_a_mod_twelve` | `Theorem1/MultiplesOfFour.lean` |
| **Theorem 1 (b)** | `theorem1_b` | n − 1 columns in `Theorem1/SaturatedOdd.lean` (the determinant of the columns and the all-ones vector) and `Theorem1/Saturated.lean` (the factor 3). The classes start from the reduction lemma: n ≡ 7 (mod 8) in `Theorem1/ThreeSquares.lean` (three squares); n ≡ 5 (mod 8) in `Theorem1/FiveModEight.lean` (three aligning reflections and a descent modulo 8); n ≡ 13, 17, 21 (mod 24) in `Theorem1/ClassesMod24.lean` (the same with a descent modulo a prime q ≡ 3 (mod 4)); n ≡ 19 (mod 24) in `Theorem1/NineteenMod24.lean` (the vector product of two vectors of ℚ³, and a descent modulo a prime q ≡ 3 (mod 4)) |
| **Proposition 1**: two circulant blocks with a border | `proposition1` | `Theorem2/Proposition1.lean` |
| **Theorem 2**, the upper bounds: k\*(16) ≤ 14, k\*(28) ≤ 26, k\*(29) ≤ 26, k\*(40) ≤ 38, k\*(52) ≤ 50. The designs: `../designs/check_designs.py` | `theorem2_upper` | Theorem 1 |
| **Proposition 2** | `proposition2_levels`, `proposition2_inner_product` | `Theorem3/Latin.lean`, `Theorem3/Sum.lean` |
| **Theorem 3 (a)**: k\*(n) = n − 2 for n = 2^m, m ≥ 4 a power of 2 | `theorem3_a` | `Theorem3/Rule.lean`, with `Weights.lean`, `FieldModel.lean`, `Field.lean` |
| **Theorem 3 (b)**: n − 2 columns exist exactly when m is a power of 2 | `theorem3_b` | `Theorem3/PowersOfTwo.lean` |
| **Lemmas 1 to 4** (Appendix B.3) | `lemma1`, `lemma2`, `lemma3`, `lemma4` | `Theorem4/Stack.lean`, `Product.lean`, `Cube.lean`, `OrthogonalArray.lean` |
| **Theorem 4 (a)** | `theorem4_a` | `Theorem4/All.lean`, with `ResidueClasses.lean`, `Dirichlet.lean` |
| **Theorem 4 (b)** | `theorem4_b` | `Theorem4/Rate.lean`, with `Lift.lean`, `Tournament.lean`, `Paley.lean` |
| **Theorem 4 (c)** | `theorem4_c` | `Theorem4/Rate.lean`, with `Signs.lean` |
| **Theorem 5**: the bound, the distances of a design whose runs split into classes, and the case of equality | `theorem5_bound`, `theorem5_classes`, `theorem5_equality` | `Theorem5/Bound.lean`, `Theorem5/Converse.lean` |
| **Corollary 1** | `corollary1`, `corollary1_sub_four` | `Theorem5/Converse.lean` |
| **Theorem 6**: every design with n − 2 columns has two classes when (n² − 1)/3 is squarefree; the bound of Theorem 5 is attained; the statement for integer arrays; the run sizes up to 400; 52 runs | `theorem6`, `theorem6_attains`, `theorem6_columns`, `theorem6_run_sizes`, `theorem6_52` | `Theorem6/TwoClasses.lean` |
| The runs as a shadow (Section 2): X Xᵀ · X Xᵀ = S · X Xᵀ and every row of X Xᵀ sums to zero, so the runs are the orthogonal projection of a regular simplex | `shadow_of_simplex` | `Theorem5/Shadow.lean` |
| The general form behind the classes modulo 24 of Theorem 1 (b) (Section 3, the idea of the proof of (b)): if n ≡ 1 (mod 4) and a prime q ≡ 3 (mod 4) divides n + 1 and divides S to an odd power, then k\*(n) ≤ n − 4; for example k\*(125) ≤ 121 | `prime_divisor_bound`, `prime_divisor_125` | `Theorem1/ClassesMod24.lean` |
| Of the multiples of 4 up to 400, Theorem 1 (a) allows n − 2 columns for 21 and excludes them for 79 (Section 3) | `allowed400_eq`, `allowed400_sum_of_two_squares`, `no_olh_upto_400` | `Remarks/UpTo400.lean` |
| Grid designs (Section 4.1): the equation between the small sequences; the congruence between the sequences, between the columns j and q + j, and the distance in these two columns. That the designs with 16, 28 and 40 runs are grid designs: `../programs/two_circulant/grid_family.py` | `grid_designs_equations`, `grid_designs_congruence`, `grid_designs_columns`, `grid_designs_distance` | `Theorem2/Grid.lean` |
| The other remarks: the reduction lemma for rational matrices whose columns are mutually orthogonal, have squared length S and sum to zero (`rational_reduction_lemma`), and for 4 dividing n such a matrix with n − 2 columns exists if and only if 3(n² − 1) is a sum of two squares (`rational_matrices_iff`, proved in `Theorem1/Rational.lean`); run sizes 12m + 4 (`remark_twelve_m_plus_four`); the border equation (`border_iff`, `border_levels`); two levels that are congruent modulo n + 1 are equal (`levels_modulo`); k\*(2^m) ≤ 2^m − 3 when m is not a power of 2 (`powers_of_two_upper`); a design of Proposition 1 with the border rows (u, r) and (r, −u) attains the bound of Theorem 5 (`circulant_blocks_border`, proved in `Theorem5/Border.lean`); the distances of the designs of Theorem 3 (`distances_theorem3_a`) | see `Remarks.lean` | `Theorem1/Reduction.lean`, `Theorem1/Rational.lean`, `Remarks/Border.lean`, `Theorem2/Grid.lean`, `Theorem5/Border.lean`, `Theorem5/Rule.lean` |

## What each result takes from Mathlib

Beyond these parts of Mathlib, only the Lean kernel and the three standard axioms have to be trusted.
(This was Table 3 of the paper until 1 December 2026.)

| Result | Lean statements | Taken from Mathlib |
|---|---|---|
| Theorem 1 and the reduction lemma | `theorem1_a`, `theorem1_a_sum_of_two_squares`, `theorem1_a_equivalent`, `theorem1_a_mod_twelve`, `theorem1_b`, `reduction_lemma` | Lagrange's four-square theorem, the theorem on sums of two squares, determinants |
| Proposition 1 | `proposition1` | Lists and arithmetic |
| Theorem 2 | `theorem2_upper`: the upper bounds, which are those of Theorem 1. The five designs are checked by `../designs/check_designs.py` | As for Theorem 1 |
| Proposition 2 | `proposition2_levels`, `proposition2_inner_product`. Linear independence is stated as the proof uses it: the map from the runs to the values of the m contrasts is injective | Nothing |
| Theorem 3 | `theorem3_a`, `theorem3_b`. The bilinear form on K is the dot product of the coordinates in the basis 1, τ, …, τ^(m−2) | The finite fields, the theorem on sums of two squares |
| Lemmas 1 to 4 and Theorem 4 | `lemma1`, `lemma2`, `lemma3`, `lemma4`, `theorem4_a`, `theorem4_b`, `theorem4_c`. Lemma 4 is proved in the form that its proof uses: an orthogonal array of strength two with s² rows, k columns and s symbols gives an OLH(s², 2⌊k/2⌋) | The finite fields, the quadratic character, Dirichlet's theorem, the primes |
| Theorem 5 and Corollary 1 | `theorem5_bound`, `theorem5_classes`, `theorem5_equality`, `corollary1`, `corollary1_sub_four` | Sums and arithmetic |
| Theorem 6 | `theorem6`, `theorem6_attains`, `theorem6_columns`, `theorem6_run_sizes`, `theorem6_52`. The third is the statement for integer arrays that the remark after the proof describes | Determinants |
| The remarks | `Remarks.lean`: the general form behind the classes modulo 24, the rational matrices, the run sizes up to 400 and the run sizes 12m + 4 (Section 3), the border equation and the grid designs (Section 4.1), the runs as a shadow (Section 2), the distances in the designs of Proposition 1 and of Theorem 3 (Section 5) | As above |

## Statements that the paper does not use

`Further.lean` states them. The paper had some of them in earlier versions; the designs they concern are
in `../designs`.

| Statement | Lean | Proof in |
|---|---|---|
| Four circulant blocks in the Goethals–Seidel array with a border: conditions (i) to (iii) give an OLH(n, 4q) | `four_blocks` | `Theorem2/FourBlocks.lean` |
| Two runs of the same block of such a design are at squared distance 2S | `four_blocks_distance` | `Theorem2/Blocks.lean` |
| The table of `../designs/README.md`: the column "Upper bound" | `table_upper_bounds` | `Further.lean` |
| Every OLH(52, 48) has two runs closer than the bound of Theorem 5 | `corollary1_52_48` | `Theorem5/Converse.lean` |
| In the situation of Theorem 6, for a prime p dividing (n² − 1)/3, a combination of the columns vanishes modulo p exactly when its coefficients are, modulo p, a combination of the runs (the runs generate a self-dual code modulo p) | `runs_modulo_p` | `Theorem6/ModP.lean` |
| The coupling of Lin, Mukerjee and Tang (2009): an OLH(q, p) with q a prime power gives an OLH(q², 2⌊(q + 1)/2⌋p) | `squares` | `Further/Couple.lean` |

## How the proofs follow the paper

* **Theorem 1.** As in Section 3 and, for part (b), Appendix B.1. Apart from the statements on n − 1 columns, every part starts from
  the reduction lemma (`reduction` in `Theorem1/Reduction.lean`): if 4 divides n + r, a design with k
  columns gives r + 1 mutually orthogonal vectors with n + r − k rational coordinates and squared
  lengths Sn, S, …, S. It is proved for rational vectors that are mutually orthogonal, have squared
  length S and sum to zero (`reduction_rat`), which is all that is used of a design. Its proof uses Lagrange's four-square theorem (Mathlib), a quaternion matrix on
  blocks of four coordinates, and reflections that remove the columns one at a time (`cancelF`). Part
  (a) then needs the theorem on sums of two squares from Mathlib; the classes of part (b) need a
  descent each. The statements on n − 1 columns, and that a design has at most n − 1 columns
  (`cols_le_pred`), are proved with determinants.
* **Theorem 2.** Lean has Proposition 1 as a general statement and the upper bounds. The designs are
  not in Lean.
* **Theorem 3.** As in the paper. (a): the orthogonality of the columns is checked contrast by
  contrast, for a primitive element of the finite field from Mathlib. (b): Theorem 1 (a) and the theorem
  on sums of two squares; for 4 runs the design with 2 columns.
* **Theorem 4.** The proof is the one of Appendix B.3. Dirichlet's theorem on primes in arithmetic
  progressions and the finite fields are from Mathlib.
* **Theorem 5.** As in Appendix B.4: the bound and the case of equality are computed from the matrix of
  the inner products of the runs.
* **Theorem 6.** The proof is the one of Appendix B.5.
* **The table of `../designs/README.md`** (`Further.lean`). The upper bounds are those of Theorem 1.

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
| `Theorem1/` | `Cancellation.lean` (inner products, reflections, the quaternion map), `Reduction.lean` (the cancellation step and the reduction lemma, proved for rational vectors), `Rational.lean` (the converse for rational vectors), `SumOfTwoSquares.lean`, `MultiplesOfFour.lean` (Theorem 1 (a)), `ThreeSquares.lean`, `FiveModEight.lean`, `ClassesMod24.lean`, `NineteenMod24.lean` (the classes of Theorem 1 (b)), `Saturated.lean` (no n − 1 columns when 4 or 3 divides n), `SaturatedOdd.lean` (at most n − 1 columns; n − 1 columns for odd n), `OddRunSizes.lean` (Theorem 1 (b) as one bound, and the bounds of Table 2 for odd run sizes), `Criterion.lean` (remarks on the condition of Theorem 1 (a)) |
| `Theorem2/` | `Proposition1.lean`, `Grid.lean` (the grid designs, for `Remarks.lean`), `FourBlocks.lean` (four circulant blocks, for `Further.lean`), `Blocks.lean` (the runs of a circulant block, for `Theorem5/Border.lean`; two runs of the same block of a design from four circulant blocks are at squared distance 2S, for `Further.lean`) |
| `Theorem3/` | `Sum.lean`, `Latin.lean` (Proposition 2), `Weights.lean`, `Rule.lean`, `FieldModel.lean`, `Field.lean` (Theorem 3 (a)), `PowersOfTwo.lean` (Theorem 3 (b)) |
| `Theorem4/` | `Stack.lean`, `Product.lean`, `Cube.lean`, `OrthogonalArray.lean` (Lemmas 1 to 4), `ResidueClasses.lean`, `Dirichlet.lean`, `All.lean` (Theorem 4 (a)), `Lift.lean`, `Tournament.lean`, `Paley.lean`, `Signs.lean`, `Rate.lean` (Theorem 4 (b) and (c)) |
| `Theorem5/` | `Groups.lean`, `Bound.lean`, `Converse.lean` (Theorem 5 and Corollary 1), `Rule.lean` (the designs of Theorem 3 attain the bound), `Border.lean` (the designs of Proposition 1 with the border of two rows attain the bound), `Shadow.lean` (the runs as a shadow) |
| `Theorem6/` | `TwoClasses.lean` (Theorem 6), `ModP.lean` (the runs modulo a prime, for `Further.lean`) |
| `Remarks/` | `UpTo400.lean`, `Border.lean` |
| `Further/` | `Couple.lean` |

Earlier versions of this folder had second proofs of several results, statements outside the paper and,
until 1 December 2026, every design as a table of rows with checks of single designs (78 files). They
were removed so that each result has one proof and the folder has the theorems only; they are in the
history of the repository up to commit `cbf37e8`. The designs of Theorem 2 as sequences, the designs of
Theorem 3 (d) and a Lean proof of Proposition 5 of the earlier version of the paper, and the small
designs with 5 to 13 runs, were in Lean until
commit `34c0eb4`.

The doubling step (Proposition 4 and Theorem 3 (b) of the earlier version of the paper, the designs with
n − 4 columns for 32, 512, … runs, and the doubling step in matrix form) was in Lean until commit
`bb6919f`, in `Theorem3/Plus.lean`, `Theorem3/Doubling.lean` and `Theorem5/PowersOfTwo.lean`. It was removed
when the paper dropped the result, because nothing else uses these proofs.

The statement that two runs of the same circulant block of a design of Proposition 1 are at squared
distance 2S (`circulant_blocks_1`, with any border) was in Lean until commit `94a1b8d`. The paper now
states the stronger fact for the border of two rows (`circulant_blocks_border`), and nothing else used the
older proof.
