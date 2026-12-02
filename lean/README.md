# Lean proofs

Every theorem, proposition, lemma and corollary of the paper is stated in Lean and has one proof.
The statements are in nine files, named after the paper:

| File | What it states |
|---|---|
| `OLH.lean` | The definitions: `IsOLH n k D` (the list of rows `D` is an orthogonal Latin hypercube with n runs and k columns, in the integer scaling of Section 2), `HasOLH n k` (one exists), `ColsLe n k` (no design with n runs has more than k columns) and `KStar n k` (k\*(n) = k). |
| `Theorem1.lean` | Theorem 1 (upper bounds) and the reduction lemma |
| `Theorem2.lean` | Theorem 2 (exact values from circulant blocks), Proposition 1 and Proposition 2 (grid designs) |
| `Theorem3.lean` | Theorem 3 (powers of two) and Propositions 3, 4 and 5 |
| `Theorem4.lean` | Theorem 4 (growth) and Lemmas 1 to 4 |
| `Theorem5.lean` | Theorem 5 (distances between runs) and Corollary 1 |
| `Theorem6.lean` | Theorem 6 (designs with n − 2 columns have two classes) |
| `Remarks.lean` | The other general statements of the paper that are checked: the remarks after the theorems |
| `Further.lean` | Statements that the paper does not use: four circulant blocks, the table of `../designs/README.md`, and remarks of earlier versions of the paper |

Each of these files is short: it restates the result in the words of the paper and proves it in one
line from the folder of the same name. To read what is proved, read these files; to read a proof, open
the folder.

Lean has the theorems and no tables of designs. The five designs of Theorem 2 are given by their
sequences and borders, as in Appendix A, and Lean evaluates the conditions of Proposition 1 for them
(`Theorem2/Examples.lean`, which also has the two designs from four circulant blocks of `Further.lean`);
the designs of Theorem 3 (a) to (c) are proved for every run size, and for Theorem 3 (d) Lean evaluates the
conditions of Proposition 5 for the sequences of Table 2 (`Theorem3/ArrayExamples.lean`). All design files are in `../designs`, where
`check_designs.py` checks each against the definition with exact integer arithmetic, and what the paper
says about single designs (distances between runs, second-order correlations) is checked by the
programs in `../programs`.

## Building

```sh
./build.sh
```

This needs [elan](https://github.com/leanprover/elan). It runs `lake exe cache get` (Lean 4.36.0,
Mathlib v4.36.0 and its prebuilt cache, about 6 GB), then `lake build`, then
`lake env lean Check.lean > check_output.txt`. After the download the build takes a few minutes on
two cores and needs about 4 GB of memory.

`Check.lean` prints the statement of each of the 70 theorems of the files above and the axioms it
depends on: the 57 statements of the paper first, then the 13 of `Further.lean`. `check_output.txt` is its output from our build; after yours, `git diff check_output.txt`
should show nothing. No theorem depends on an axiom other than the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No file contains `sorry` or `native_decide`.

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
| **Proposition 2 (grid designs)**: (a) the equation between the small sequences; (b) the congruence between the sequences, between the columns j and q + j, and the distance in these two columns | `proposition2_equations`, `proposition2_congruence`, `proposition2_columns`, `proposition2_distance` | `Theorem2/Grid.lean` |
| **Theorem 2**: k\*(16) = 14, k\*(28) = 26, k\*(29) = 26, k\*(40) = 38, k\*(52) = 50 | `theorem2` | `Theorem2/Examples.lean` for the designs (conditions (i) to (iii) of Proposition 1 on the sequences of Appendix A); Theorem 1 for the bounds |
| **Proposition 3** | `proposition3_levels`, `proposition3_inner_product` | `Theorem3/Latin.lean`, `Theorem3/Sum.lean` |
| **Proposition 4** (doubling, for marked columns) | `proposition4_step`, `proposition4` | `Theorem3/Plus.lean` |
| **Theorem 3 (a)**: k\*(n) = n − 2 for n = 2^m, m ≥ 4 a power of 2 | `theorem3_a` | `Theorem3/Rule.lean`, with `Weights.lean`, `FieldModel.lean`, `Field.lean` |
| **Theorem 3 (b)**: n − 2^(t+1) columns for n = 2^(2^k + t); k\*(n) ≥ n − √(2n) | `theorem3_b`, `theorem3_b_sqrt` | `Theorem3/Plus.lean`, `Theorem3/PowersOfTwo.lean` |
| **Theorem 3 (c)** | `theorem3_c`, `theorem3_c_plus_one` | `Theorem3/PowersOfTwo.lean` |
| **Proposition 5 (four blocks)**: a 4 × 4 array of weighted sequences gives n − 4 columns for n = 2^m runs when the weights of each row are ±1, …, ±2^(m−1), the contrasts of each row are independent and the product of the array with its transpose is diagonal | `proposition5` | `Theorem3/Array.lean` |
| **Theorem 3 (d)**: n − 4 columns for 64, 128, 1024, 2048 and 4096 runs; n − 4 ≤ k\*(n) ≤ n − 3 for n = 2^m with m from 5 to 12 other than 8 | `theorem3_d`, `theorem3_d_range` | `Theorem3/ArrayExamples.lean` (the kernel evaluates the conditions of Proposition 5); Theorem 3 (c) |
| **Lemmas 1 to 4** (Appendix B.2) | `lemma1`, `lemma2`, `lemma3`, `lemma4` | `Theorem4/Stack.lean`, `Product.lean`, `Cube.lean`, `OrthogonalArray.lean` |
| **Theorem 4 (a)** | `theorem4_a` | `Theorem4/All.lean`, with `ResidueClasses.lean`, `Dirichlet.lean` |
| **Theorem 4 (b)** | `theorem4_b` | `Theorem4/Rate.lean`, with `Lift.lean`, `Tournament.lean`, `Paley.lean` |
| **Theorem 4 (c)** | `theorem4_c` | `Theorem4/Rate.lean`, with `Signs.lean` |
| **Theorem 5**: the bound, the distances of a design whose runs split into classes, and the case of equality | `theorem5_bound`, `theorem5_classes`, `theorem5_equality` | `Theorem5/Bound.lean`, `Theorem5/Converse.lean` |
| **Corollary 1** | `corollary1`, `corollary1_sub_four` | `Theorem5/Converse.lean` |
| **Theorem 6**: every design with n − 2 columns has two classes when (n² − 1)/3 is squarefree; the bound of Theorem 5 is attained; the statement for integer arrays; the run sizes up to 400; 52 runs | `theorem6`, `theorem6_attains`, `theorem6_columns`, `theorem6_run_sizes`, `theorem6_52` | `Theorem6/TwoClasses.lean` |
| The runs as a shadow (Section 2): X Xᵀ · X Xᵀ = S · X Xᵀ and every row of X Xᵀ sums to zero, so the runs are the orthogonal projection of a regular simplex | `shadow_of_simplex` | `Theorem5/Shadow.lean` |
| Each of k\*(11), k\*(12) and k\*(13) is 8 or 9 (Section 6) | `small_run_sizes` | `Remarks/Small.lean` |
| Of the multiples of 4 up to 400, Theorem 1 (a) allows n − 2 columns for 21 and excludes them for 79 (Section 3) | `allowed400_eq`, `allowed400_sum_of_two_squares`, `no_olh_upto_400` | `Remarks/UpTo400.lean` |
| The other remarks: run sizes 12m + 4 (`remark_twelve_m_plus_four`); the border equation (`border_iff`, `border_levels`); the designs with 16, 28 and 40 runs are grid designs (`levels_modulo`, `grid_designs_16_28_40`); two runs of the same circulant block of a design of Proposition 1 are at squared distance 2S (`circulant_blocks_1`, `circulant_blocks_1_rows`); the distances of the designs of Theorem 3 (`distances_theorem3_a`, `distances_theorem3_b`) | see `Remarks.lean` | `Remarks/Border.lean`, `Theorem2/Blocks.lean`, `Theorem2/Examples.lean`, `Theorem5/Rule.lean`, `Theorem5/PowersOfTwo.lean` |

## Statements that the paper does not use

`Further.lean` states them. The paper had some of them in earlier versions; the designs they concern are
in `../designs`.

| Statement | Lean | Proof in |
|---|---|---|
| Four circulant blocks in the Goethals–Seidel array with a border: conditions (i) to (iii) give an OLH(n, 4q) | `four_blocks` | `Theorem2/FourBlocks.lean` |
| Designs with n − 4 columns from four circulant blocks for 52 and 56 runs; 52 ≤ k\*(56) ≤ 53 | `four_blocks_52_56` | `Theorem2/Examples.lean`; Theorem 1 |
| Two runs of the same block of such a design are at squared distance 2S | `four_blocks_distance` | `Theorem2/Blocks.lean` |
| The table of `../designs/README.md`: the column "Upper bound" and the known values | `table_upper_bounds`, `table_known_values` | `Further.lean`, `Remarks/Small.lean` |
| Every OLH(52, 48) has two runs closer than the bound of Theorem 5 | `corollary1_52_48` | `Theorem5/Converse.lean` |
| In the situation of Theorem 6, for a prime p dividing (n² − 1)/3, a combination of the columns vanishes modulo p exactly when its coefficients are, modulo p, a combination of the runs (the runs generate a self-dual code modulo p) | `runs_modulo_p` | `Theorem6/ModP.lean` |
| The doubling step from two runs, and in matrix form for arbitrary designs | `doubling_from_two_runs`, `doubling_matrix_step`, `doubling_matrix` | `Theorem3/Plus.lean`, `Theorem3/Doubling.lean` |
| 14 columns for every multiple of 16 runs, 26 for every multiple of 28 | `multiples_of_16`, `multiples_of_28` | `Further/Multiples.lean` |
| The coupling of Lin, Mukerjee and Tang (2009): an OLH(q, p) with q a prime power gives an OLH(q², 2⌊(q + 1)/2⌋p) | `squares` | `Further/Couple.lean` |

## How the proofs follow the paper

* **Theorem 1.** As in Section 3. Apart from the statements on n − 1 columns, every part starts from
  the reduction lemma (`reduction` in `Theorem1/Reduction.lean`): if 4 divides n + r, a design with k
  columns gives r + 1 mutually orthogonal vectors with n + r − k rational coordinates and squared
  lengths Sn, S, …, S. Its proof uses Lagrange's four-square theorem (Mathlib), a quaternion matrix on
  blocks of four coordinates, and reflections that remove the columns one at a time (`cancelF`). Part
  (a) then needs the theorem on sums of two squares from Mathlib; the classes of part (b) need a
  descent each. The statements on n − 1 columns, and that a design has at most n − 1 columns
  (`cols_le_pred`), are proved with determinants.
* **Theorem 2.** Each design is given by its sequences and its border, and Lean checks conditions (i)
  to (iii) of Proposition 1 for them. The design is the array of the proposition; no table of its
  rows is needed.
* **Theorem 3.** As in the paper. (a): the orthogonality of the columns is checked contrast by
  contrast, for a primitive element of the finite field from Mathlib. (b): Proposition 4, the doubling
  step for marked columns, applied t times to the rule and to the rule with the second weight sequence
  reversed (`Theorem3/Plus.lean`). (d): Proposition 5 is the proof of (a) for four blocks of sequences
  that are given as data. The field is a shift register, and the conditions are finite computations:
  the order of the primitive element, the independence of the contrasts of each row (no nonzero run is
  orthogonal to all of them) and the product of the array with its transpose, at the turns where two
  terms meet. `Theorem3/ArrayExamples.lean` is written by `../programs/rule/gen_array_lean.py`, and the
  kernel evaluates the conditions (`decide +kernel`, about half a minute and 2 GB for the six designs).
  The doubling step for arbitrary designs, as a statement about
  matrices, is in `Further.lean` (`doubling_matrix_step`, `doubling_matrix`, proved in
  `Theorem3/Doubling.lean`).
* **Theorem 4.** The proof is the one of Appendix B.2. Dirichlet's theorem on primes in arithmetic
  progressions and the finite fields are from Mathlib.
* **Theorem 5.** As in Appendix B.3: the bound and the case of equality are computed from the matrix of
  the inner products of the runs.
* **Theorem 6.** The proof is the one of Appendix B.4.
* **The table of `../designs/README.md`** (`Further.lean`). The upper bounds are those of Theorem 1,
  and the known values follow from Theorems 1 to 3 and the designs with 4, 5 and 7 runs. The designs
  with 5, 7, 11, 12 and 13 runs are small tables, checked at once by the kernel (`decide +kernel`).

Not in Lean, and checked by programs with exact integer arithmetic instead: every design file
(`../designs/check_designs.py`); the distances between the runs of the designs of Section 5
(`../programs/distances/distances.py`); the second-order correlations of Section 4.1
(`../programs/second_order/second_order.py`).

Not in Lean: the numbers of columns of published designs, and the values k\*(8) and k\*(9), which
are taken from the literature; Conjecture 1 and the open questions.

## The folders

| Folder | Files |
|---|---|
| `OLH/` | `Lists.lean`: sums and inner products of lists. `Entries.lean`: a design as a function of row and column. |
| `Theorem1/` | `Cancellation.lean` (inner products, reflections, the quaternion map), `Reduction.lean` (the cancellation step and the reduction lemma), `SumOfTwoSquares.lean`, `MultiplesOfFour.lean` (Theorem 1 (a)), `ThreeSquares.lean`, `FiveModEight.lean`, `ClassesMod24.lean`, `NineteenMod24.lean` (the classes of Theorem 1 (b)), `Saturated.lean` (no n − 1 columns when 4 or 3 divides n), `SaturatedOdd.lean` (at most n − 1 columns; n − 1 columns for odd n), `OddRunSizes.lean` (Theorem 1 (b) as one bound, and the bounds of Table 2 for odd run sizes), `Criterion.lean` (remarks on the condition of Theorem 1 (a)) |
| `Theorem2/` | `Proposition1.lean`, `FourBlocks.lean` (four circulant blocks, for `Further.lean`), `Examples.lean` (the five designs of Theorem 2 and the two designs of `four_blocks_52_56` as designs of these propositions, and x, y for the grid designs with 16, 28 and 40 runs), `Grid.lean` (Proposition 2), `Blocks.lean` (two runs of the same circulant block are at squared distance 2S, the remark of Section 5) |
| `Theorem3/` | `Sum.lean`, `Latin.lean` (Proposition 3), `Weights.lean`, `Rule.lean`, `FieldModel.lean`, `Field.lean` (Theorem 3 (a)), `Plus.lean` (Proposition 4 and Theorem 3 (b)), `PowersOfTwo.lean` (Theorem 3 (b) and (c)), `Array.lean` (Proposition 5), `ArrayExamples.lean` (the designs of Theorem 3 (d), and the design with 8 runs and 4 columns), `Doubling.lean` (the doubling step in matrix form, for `Further.lean`) |
| `Theorem4/` | `Stack.lean`, `Product.lean`, `Cube.lean`, `OrthogonalArray.lean` (Lemmas 1 to 4), `ResidueClasses.lean`, `Dirichlet.lean`, `All.lean` (Theorem 4 (a)), `Lift.lean`, `Tournament.lean`, `Paley.lean`, `Signs.lean`, `Rate.lean` (Theorem 4 (b) and (c)) |
| `Theorem5/` | `Groups.lean`, `Bound.lean`, `Converse.lean` (Theorem 5 and Corollary 1), `Rule.lean`, `PowersOfTwo.lean` (the designs of Theorem 3 attain the bound) |
| `Theorem6/` | `TwoClasses.lean` (Theorem 6), `ModP.lean` (the runs modulo a prime, for `Further.lean`) |
| `Remarks/` | `UpTo400.lean`, `Border.lean`, `Small.lean` (the designs with 11, 12 and 13 runs and 8 columns) |
| `Further/` | `Multiples.lean`, `Couple.lean` |

`Theorem2/Examples.lean` is written by `../programs/gen_theorem2_lean.py` from the files in
`../designs`; running the script again gives the same file.

Earlier versions of this folder had second proofs of several results, statements outside the paper and,
until 1 December 2026, every design as a table of rows with checks of single designs (78 files). They
were removed so that each result has one proof and the folder has the theorems only; they are in the
history of the repository up to commit `cbf37e8`.
