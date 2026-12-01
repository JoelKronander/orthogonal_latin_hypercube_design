# Orthogonal Latin hypercubes: Lean proofs, designs and search programs

Files for the paper *On the maximum number of columns of an orthogonal Latin hypercube: upper bounds
and designs that attain them* (Joel Kronander).

An orthogonal Latin hypercube OLH(n, k) is an n × k matrix in which every column is a rearrangement of the
n equally spaced levels and every two different columns have inner product 0. k\*(n) is the largest k for
which one exists.

## What is here

| Folder | Contents |
|---|---|
| [`lean/`](lean/) | The Lean 4 proofs: one statement and one proof for each theorem, proposition, lemma and corollary of the paper, and the designs. [`lean/README.md`](lean/README.md) has the table from the statements of the paper to the Lean theorems. |
| [`designs/`](designs/) | The designs of the paper as text and JSON files, and `check_designs.py`, which checks all of them with exact integers. |
| [`programs/`](programs/) | The search and checking programs that the paper names. `programs/README.md` has one line for each. |

## How to check

```sh
python3 designs/check_designs.py      # every design file, exact integers, a few seconds
cd lean && ./build.sh                 # all Lean proofs: downloads Mathlib (about 6 GB), then about ten minutes
```

Lean 4.36.0 with Mathlib v4.36.0. No file contains `sorry` or `native_decide`, and every theorem depends
only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
`lean/check_output.txt` has the printed statements and axioms.

## The results in Lean

| Result | Lean theorem | File |
|---|---|---|
| Theorem 1: the upper bounds; the reduction lemma | `reduction_lemma`, `theorem1_a`, `theorem1_a_sum_of_two_squares`, `theorem1_a_equivalent`, `theorem1_a_mod_twelve`, `theorem1_b` | `lean/Theorem1.lean` |
| Theorem 2: k\*(16) = 14, k\*(28) = 26, k\*(29) = 26, k\*(40) = 38, k\*(52) = 50; 52 ≤ k\*(56) ≤ 53; Propositions 1 and 2 | `theorem2_a`, `theorem2_b`, `proposition1`, `proposition2` | `lean/Theorem2.lean` |
| Theorem 3: the powers of two; Propositions 3 and 4 | `theorem3_a`, `theorem3_b`, `theorem3_b_sqrt`, `theorem3_c`, `theorem3_c_plus_one`, `proposition3_levels`, `proposition3_inner_product`, `proposition4` | `lean/Theorem3.lean` |
| Theorem 4: growth; Lemmas 1 to 4 | `theorem4_a`, `theorem4_b`, `theorem4_c`, `lemma1` to `lemma4` | `lean/Theorem4.lean` |
| Theorem 5: the distances between runs; Corollary 1 | `theorem5_bound`, `theorem5_classes`, `theorem5_equality`, `corollary1` | `lean/Theorem5.lean` |
| Theorem 6: designs with n − 2 columns have two classes when (n² − 1)/3 is squarefree | `theorem6`, `theorem6_attains`, `theorem6_columns`, `theorem6_run_sizes`, `theorem6_52` | `lean/Theorem6.lean` |
| Table 2 and the designs of Appendix A | `table2_designs`, `table2_upper_bounds`, `table2_known_values` | `lean/Designs.lean` |
| The remarks of the paper that are checked | | `lean/Remarks.lean` |

Not in Lean: the density statement in the remarks on Theorem 1 (Landau's theorem), two computational
remarks that no proof uses (the search over borders of six rows, and the projections and second-order
correlations of the design with 256 runs), and the numbers taken from the literature in Table 2.
The exhaustive searches for 11 and 12 runs are computations outside the paper
(`programs/exhaustive/README.md`).

`programs/removed_from_paper.md` has the text that was cut from the paper. Until 30 November 2026 the
folder `lean/` also had second proofs of several results and designs that the paper no longer uses;
they are in the history of the repository up to commit `904efdf`.

Until 1 December 2026 the paper had a Proposition 5, the condition from the Hasse invariants of
rational quadratic forms, proved in Lean with the p-adic Hilbert symbol of the ATLAS project. Theorem 1
no longer needs it, and it was removed; it is in the history of the repository up to commit `1400225`,
and its text is in `programs/removed_from_paper.md`.