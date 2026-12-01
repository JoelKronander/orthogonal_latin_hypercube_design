# Lean proofs

Every theorem, proposition, lemma and corollary of the paper has one statement in Lean and one proof.
The statements are in seven files, named after the paper:

| File | What it states |
|---|---|
| `OLH.lean` | The definitions: `IsOLH n k D` (the list of rows `D` is an orthogonal Latin hypercube with n runs and k columns, in the integer scaling of Section 2), `HasOLH n k` (one exists), `ColsLe n k` (no design with n runs has more than k columns) and `KStar n k` (k\*(n) = k). |
| `Theorem1.lean` | Theorem 1 (upper bounds) and Proposition 5 |
| `Theorem2.lean` | Theorem 2 (exact values from circulant blocks) and Propositions 1 and 2 |
| `Theorem3.lean` | Theorem 3 (powers of two) and Propositions 3 and 4 |
| `Theorem4.lean` | Theorem 4 (growth) and Lemmas 1 to 4 |
| `Theorem5.lean` | Theorem 5 (distances between runs) and Corollary 1 |
| `Theorem6.lean` | Theorem 6 (designs with n − 2 columns have two classes) |
| `Designs.lean` | Table 2 and the designs of Appendix A |
| `Remarks.lean` | The other statements of the paper that are checked: the remarks after the theorems, the second-order correlations, the distances of single designs |

Each of these files is short: it restates the result in the words of the paper and proves it in one
line from the folder of the same name. To read what is proved, read these files; to read a proof, open
the folder.

## Building

```sh
./build.sh
```

This needs [elan](https://github.com/leanprover/elan). It runs `lake exe cache get` (Lean 4.36.0,
Mathlib v4.36.0 and its prebuilt cache, about 6 GB), then `lake build`, then
`lake env lean Check.lean > check_output.txt`. After the download the build takes about ten minutes on
two cores and needs about 4 GB of memory.

`Check.lean` prints the statement of each of the 104 theorems of the files above and the axioms it
depends on. `check_output.txt` is its output from our build; after yours, `git diff check_output.txt`
should show nothing. No theorem depends on an axiom other than the three standard ones of Lean
(`propext`, `Classical.choice`, `Quot.sound`). No file contains `sorry` or `native_decide`.

## Where each statement is

| Statement of the paper | Lean | Proof in |
|---|---|---|
| A design with n ≥ 2 runs has at most n − 1 columns (Section 3) | `cols_le_pred` | `Theorem1/Proposition5.lean` |
| **Theorem 1 (a)**: if 4 divides n, then k\*(n) ≤ n − 2 | `theorem1_a` | `Theorem1/Saturated.lean` |
| … and a design with n − 2 columns exists only if 3(n² − 1) is a sum of two squares | `theorem1_a_sum_of_two_squares` | `Theorem1/Cancellation.lean` (the proof of Section 3: Lagrange's four squares and reflections) and `Theorem1/SumOfTwoSquares.lean`; Proposition 5 is not used |
| … the three equivalent forms of this condition | `theorem1_a_equivalent` | `Theorem1/SumOfTwoSquares.lean` |
| … k\*(n) ≤ n − 3 for n ≡ 0 or 8 (mod 12) | `theorem1_a_mod_twelve` | `Theorem1/MultiplesOfFour.lean` |
| **Theorem 1 (b)** | `theorem1_b` | Without Proposition 5. n − 1 columns in `Theorem1/SaturatedOdd.lean` (the determinant of the columns and the all-ones vector) and `Theorem1/Saturated.lean` (the factor 3); n ≡ 7 (mod 8) in `Theorem1/ThreeSquares.lean` (cancellation and three squares); n ≡ 5 (mod 8) in `Theorem1/FiveModEight.lean` (cancellation, three aligning reflections and a descent modulo 8); n ≡ 13, 17, 21 (mod 24) in `Theorem1/ClassesMod24.lean` (the same with a descent modulo a prime q ≡ 3 (mod 4)); n ≡ 19 (mod 24) in `Theorem1/NineteenMod24.lean` (cancellation to two orthogonal vectors of ℚ³, their vector product, and a descent modulo a prime q ≡ 3 (mod 4)) |
| **Proposition 5** (Appendix B) | `proposition5`, with `hilbert_symbol` for the definition of the symbol | `Theorem1/Proposition5.lean`, with `Symbol.lean`, `Witt.lean`, `HasseMain.lean`, `Hilbert.lean` |
| **Proposition 1**: two circulant blocks with a border | `proposition1` | `Theorem2/Proposition1.lean` |
| **Proposition 2**: four circulant blocks with a border | `proposition2` | `Theorem2/Proposition2.lean` |
| **Theorem 2 (a)**: k\*(16) = 14, k\*(28) = 26, k\*(29) = 26, k\*(40) = 38 | `theorem2_a` | `Theorem2/Examples1.lean`, `Examples1_40.lean` for the designs; Theorem 1 for the bounds |
| **Theorem 2 (b)**: 48 ≤ k\*(52) ≤ 50 and 52 ≤ k\*(56) ≤ 53 | `theorem2_b` | `Theorem2/Examples2.lean`; Theorem 1 |
| **Proposition 3** | `proposition3_levels`, `proposition3_inner_product` | `Theorem3/Latin.lean`, `Theorem3/Sum.lean` |
| **Proposition 4** (doubling) | `proposition4_step`, `proposition4` | `Theorem3/Doubling.lean` |
| **Theorem 3 (a)**: k\*(n) = n − 2 for n = 2^m, m ≥ 4 a power of 2 | `theorem3_a` | `Theorem3/Rule.lean`, with `Weights.lean`, `FieldModel.lean`, `Field.lean` |
| **Theorem 3 (b)**: n − 2^(t+1) columns for n = 2^(2^k + t); k\*(n) ≥ n − √(2n) | `theorem3_b`, `theorem3_b_sqrt` | `Theorem3/Plus.lean`, `Theorem3/PowersOfTwo.lean` |
| **Theorem 3 (c)** | `theorem3_c`, `theorem3_c_plus_one` | `Theorem3/PowersOfTwo.lean` |
| **Lemmas 1 to 4** (Appendix C.2) | `lemma1`, `lemma2`, `lemma3`, `lemma4` | `Theorem4/Stack.lean`, `Product.lean`, `Cube.lean`, `OrthogonalArray.lean` |
| **Theorem 4 (a)** | `theorem4_a` | `Theorem4/All.lean`, with `ResidueClasses.lean`, `Dirichlet.lean` |
| **Theorem 4 (b)** | `theorem4_b` | `Theorem4/Rate.lean`, with `Lift.lean`, `Tournament.lean`, `Paley.lean` |
| **Theorem 4 (c)** | `theorem4_c` | `Theorem4/Rate.lean`, with `Signs.lean` |
| **Theorem 5**: the bound, the distances of a design whose runs split into classes, and the case of equality | `theorem5_bound`, `theorem5_classes`, `theorem5_equality` | `Theorem5/Bound.lean`, `Theorem5/Converse.lean` |
| **Corollary 1** | `corollary1`, `corollary1_sub_four`, `corollary1_52_48` | `Theorem5/Converse.lean` |
| **Theorem 6**: every design with n − 2 columns has two classes when (n² − 1)/3 is squarefree; the bound of Theorem 5 is attained; the statement for integer arrays; the run sizes up to 400; 52 runs | `theorem6`, `theorem6_attains`, `theorem6_columns`, `theorem6_run_sizes`, `theorem6_52` | `Theorem6/TwoClasses.lean` |
| The runs as a shadow (Section 2): X Xᵀ · X Xᵀ = S · X Xᵀ and every row of X Xᵀ sums to zero, so the runs are the orthogonal projection of a regular simplex | `shadow_of_simplex` | `Theorem5/Shadow.lean` |
| Remark after Theorem 6: for a prime p dividing (n² − 1)/3, a combination of the columns vanishes modulo p exactly when its coefficients are, modulo p, a combination of the runs (the runs generate a self-dual code modulo p) | `theorem6_mod_p` | `Theorem6/ModP.lean` |
| *Not in the paper.* Let (n² − 1)/3 = a b² with a squarefree. In a design with n − 2 columns, the vectors orthogonal to the columns and to the all-ones vector are the multiples of an integer vector s with odd entries and squared length n b², and run i has squared length (n − 1)(n² − 1)/3 − a s_i². For 28 runs: the squares of the s_i sum to 252, and either the design has two classes or some run has squared length 7018 | `odd_vector`, `odd_vector_olh`, `odd_vector_28`, `two_classes_or_long_run_28` (namespace `OLHDist`) | `Theorem6/General.lean` |
| *Not in the paper.* Odd n = n₀f² with n₀ squarefree: in a design with n − 2 columns there is an integer vector s that sums to zero, is orthogonal to the columns and has squared length f²·S/n, and run i has squared length (n − 1)S/n − n₀ s_i². For 11 runs and 9 columns: the squares of the s_i sum to 40 and run i has squared length 400 − 11 s_i² | `vector_of_odd`, `vector_11` (namespace `OLHDist`) | `Theorem6/OddRuns.lean` |
| **Table 2**: every design of the column "Our designs" exists; the column "Upper bound"; the known values | `table2_designs`, `table2_upper_bounds`, `table2_known_values` | `Designs.lean` |
| The further designs of Section 4.1 and Appendix A; the bounds for the small run sizes in Section 6 | `further_two_circulant`, `further_four_circulant`, `three_more_40`, `small_run_sizes` | `Designs.lean` |
| Of the multiples of 4 up to 400, Theorem 1 (a) allows n − 2 columns for 21 and excludes them for 79 (Section 3) | `allowed400_eq`, `allowed400_sum_of_two_squares`, `no_olh_upto_400` | `Remarks/UpTo400.lean` |
| The other remarks: run sizes 12m + 4; the border equation; second-order correlations; doubling from two runs; multiples of 16 and of 28; squares; the distances of the designs with 16 to 64 runs and of the designs of Theorem 3; the runs of a circulant block (`circulant_blocks_1`, `circulant_blocks_2`) | see `Remarks.lean` | `Remarks/`, `Designs/Distances/`, `Designs/SecondOrder/`, `Theorem5/Rule.lean`, `Theorem5/PowersOfTwo.lean` |

## How the proofs follow the paper

* **Theorem 1.** Part (a) is proved as in Section 3 (`Theorem1/Cancellation.lean`): by Lagrange's
  four-square theorem (Mathlib) the columns, mapped by a quaternion matrix on blocks of four coordinates
  and divided by S, are orthonormal; reflections remove them one at a time (`cancel`), and a vector of
  squared length 3(n² − 1) is left in the rational plane. The theorem on sums of two squares is taken
  from Mathlib. Part (b) is proved as in Section 3, also without Proposition 5: the statement on n − 1 columns
  with the determinant of the columns and the all-ones vector, and the classes of run sizes with the
  cancellation of (a) and a descent. None of the files for Theorem 1 imports the Hilbert symbol.
* **Proposition 5** (Appendix B) needs that the Hasse invariant of a rational quadratic form does not
  depend on the orthogonal basis; this is proved here (`Theorem1/Witt.lean`). The Hilbert symbol and
  its formulas are taken from five files of the ATLAS project (`MathlibExt/`, unchanged, with their
  licence). Proposition 5 is used for three more run sizes (33, 35 and 51 runs) in Table 2.
* **Theorem 2.** Each design is given by its sequences and its border, and Lean checks conditions (i)
  to (iii) of Proposition 1 or 2 for it. The designs are also in `Designs/` as lists of rows, and Lean
  checks that the two agree.
* **Theorem 3.** (a) follows the paper, with the finite field from Mathlib. (b) is proved with the
  doubling step written for contrasts: one step puts one more factor in front of every contrast
  (`Theorem3/Plus.lean`). Proposition 4, the step as a statement about matrices, is proved separately
  and for arbitrary designs; Lean does not derive (b) from it.
* **Theorem 4.** The proof is the one of Appendix C.2. Dirichlet's theorem on primes in arithmetic
  progressions and the finite fields are from Mathlib.
* **Theorem 5.** The bound is proved directly from the inner products of the runs, without Jung's
  theorem.
* **Theorem 6.** The proof is the one of Appendix C.4.
* **The designs.** A design is checked by the Lean kernel (`decide +kernel`): through Proposition 1 or 2
  for the designs from circulant blocks, column by column for the design with 64 runs
  (`Designs/Run64.lean`), and at once for the designs with 5 to 13 runs.

Not in Lean: the numbers of columns of published designs in Table 2, and the values k\*(8) and k\*(9),
which are taken from the literature; Conjecture 1 and the open questions.

## The folders

| Folder | Files |
|---|---|
| `OLH/` | `Lists.lean`: sums and inner products of lists. `Entries.lean`: a design as a function of row and column. |
| `Theorem1/` | Theorem 1, without the Hilbert symbol: `Saturated.lean` (no n − 1 columns when 4 or 3 divides n), `SaturatedOdd.lean` (n − 1 columns for odd n), `Cancellation.lean`, `SumOfTwoSquares.lean`, `MultiplesOfFour.lean` (Theorem 1 (a)), `ThreeSquares.lean`, `FiveModEight.lean`, `ClassesMod24.lean`, `NineteenMod24.lean` (the classes of Theorem 1 (b)). Proposition 5: `Symbol.lean`, `Witt.lean`, `HasseMain.lean` (quadratic forms over a field with a symbol), `Hilbert.lean` (the Hilbert symbol), `Proposition5.lean`. `OddRunSizes.lean` (Theorem 1 (b) as one bound, Proposition 5 at 33, 35 and 51 runs, and the bounds of Table 2 for odd run sizes), `Criterion.lean` (remarks on the condition of Theorem 1 (a)) |
| `Theorem2/` | `Proposition1.lean`, `Proposition2.lean`, and the designs as designs of these propositions: `Examples1.lean`, `Examples1_40.lean`, `Examples2.lean`. `Blocks.lean`: two runs of the same circulant block are at squared distance 2S (the remark of Section 5) |
| `Theorem3/` | `Sum.lean`, `Latin.lean` (Proposition 3), `Weights.lean`, `Rule.lean`, `FieldModel.lean`, `Field.lean` (Theorem 3 (a)), `Plus.lean`, `PowersOfTwo.lean` (Theorem 3 (b) and (c)), `Doubling.lean` (Proposition 4) |
| `Theorem4/` | `Stack.lean`, `Product.lean`, `Cube.lean`, `OrthogonalArray.lean` (Lemmas 1 to 4), `ResidueClasses.lean`, `Dirichlet.lean`, `All.lean` (Theorem 4 (a)), `Lift.lean`, `Tournament.lean`, `Paley.lean`, `Signs.lean`, `Rate.lean` (Theorem 4 (b) and (c)) |
| `Theorem5/` | `Groups.lean`, `Bound.lean`, `Converse.lean` (Theorem 5 and Corollary 1), `Rule.lean`, `PowersOfTwo.lean` (the designs of Theorem 3 attain the bound) |
| `Theorem6/` | `TwoClasses.lean` (Theorem 6), `ModP.lean` (the remark on the runs modulo a prime), `General.lean` (not in the paper: what the proof gives when (n² − 1)/3 is not squarefree, and the case of 28 runs), `OddRuns.lean` (not in the paper: the same argument for odd n, and the case of 11 runs) |
| `Designs/` | The designs as lists of rows: `TwoCirculant.lean` (15 to 29 runs), `TwoCirculant40.lean` and `40b`, `40c`, `40d`, `FourCirculant/Run<n>.lean` (27 designs), `Run64/` and `Run64.lean`, `Small.lean` (11, 12 and 13 runs). `Distances/` and `SecondOrder/`: the distances between the runs and the second-order correlations of single designs. |
| `Remarks/` | `UpTo400.lean`, `Border.lean`, `Multiples.lean`, `Couple.lean`, `CoupleExamples.lean` |
| `MathlibExt/` | The p-adic Hilbert symbol, from the ATLAS project (see its `README.md` and `LICENSE`) |

The design files and the files `Theorem2/Examples*.lean` are written by the scripts `gen_*.py` in
`../programs` from the files in `../designs`; running a script again gives the same file.

Earlier versions of this folder had second proofs of several results (an elementary proof of
Theorem 1 (a) with Lagrange's four-square theorem, entry-by-entry checks of the designs with 16, 256 and
65536 runs, a second route to Theorem 3 (b)) and designs that the paper no longer uses. They were
removed so that each result has one proof; they are in the history of the repository up to commit
`904efdf`.
