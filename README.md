# Orthogonal Latin hypercubes: Lean proofs, designs and programs

Files for the paper *On the maximum number of columns of an orthogonal Latin hypercube: upper bounds
and designs that attain them* (Joel Kronander).

An orthogonal Latin hypercube OLH(n, k) is an n × k matrix in which every column is a rearrangement of the
n equally spaced levels and every two different columns have inner product 0. k\*(n) is the largest k for
which one exists.

## What is here

| Folder | Contents |
|---|---|
| [`lean/`](lean/) | The Lean 4 proofs: one statement and one proof for each theorem, proposition, lemma and corollary of the paper. [`lean/README.md`](lean/README.md) has the table from the statements of the paper to the Lean theorems. |
| [`designs/`](designs/) | The designs of the paper as text and JSON files, and `check_designs.py`, which checks all of them against the definition with exact integers. |
| [`programs/`](programs/) | The programs that found the designs, that check what the paper says about single designs, and that draw the figures. `programs/README.md` has one line for each. |

## How to check

```sh
python3 designs/check_designs.py      # every design against the definition, exact integers, a few seconds
cd lean && ./build.sh                 # all Lean proofs: downloads Mathlib (about 6 GB), then a few minutes
```

The two checks divide the work. Lean proves the theorems, with the upper bounds and the constructions.
A design is a finite table, and the Python program checks the tables: that each design in `designs/`
is an orthogonal Latin hypercube, that each design from circulant blocks is the array of Proposition 1
or 2 for its sequences, and that every entry of the column "Our designs" of Table 2 has its design. The
seven designs of Theorem 2 are in Lean as well, through their sequences, so that the theorem is one
formal statement.

Lean 4.36.0 with Mathlib v4.36.0. No file contains `sorry` or `native_decide`, and every theorem depends
only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
`lean/check_output.txt` has the 61 printed statements and their axioms.

## The results in Lean

| Result | Lean theorem | File |
|---|---|---|
| Theorem 1: the upper bounds; the reduction lemma | `reduction_lemma`, `theorem1_a`, `theorem1_a_sum_of_two_squares`, `theorem1_a_equivalent`, `theorem1_a_mod_twelve`, `theorem1_b` | `lean/Theorem1.lean` |
| Theorem 2: k\*(16) = 14, k\*(28) = 26, k\*(29) = 26, k\*(40) = 38, k\*(52) = 50; 52 ≤ k\*(56) ≤ 53; Propositions 1 and 2 | `theorem2_a`, `theorem2_b`, `proposition1`, `proposition2` | `lean/Theorem2.lean` |
| Theorem 3: the powers of two; Propositions 3 and 4 | `theorem3_a`, `theorem3_b`, `theorem3_b_sqrt`, `theorem3_c`, `theorem3_c_plus_one`, `proposition3_levels`, `proposition3_inner_product`, `proposition4` | `lean/Theorem3.lean` |
| Theorem 4: growth; Lemmas 1 to 4 | `theorem4_a`, `theorem4_b`, `theorem4_c`, `lemma1` to `lemma4` | `lean/Theorem4.lean` |
| Theorem 5: the distances between runs; Corollary 1 | `theorem5_bound`, `theorem5_classes`, `theorem5_equality`, `corollary1` | `lean/Theorem5.lean` |
| Theorem 6: designs with n − 2 columns have two classes when (n² − 1)/3 is squarefree | `theorem6`, `theorem6_attains`, `theorem6_columns`, `theorem6_run_sizes`, `theorem6_52` | `lean/Theorem6.lean` |
| Table 2: the upper bounds and the known values | `table2_upper_bounds`, `table2_known_values` | `lean/Table2.lean` |
| The general remarks of the paper that are checked | | `lean/Remarks.lean` |

Not in Lean, and checked by programs with exact integer arithmetic: the column "Our designs" of Table 2
(`designs/check_designs.py`), the distances between the runs of the nine designs of Section 5
(`programs/distances/distances.py`), the second-order correlations of Section 4.1
(`programs/second_order/second_order.py`) and the seven designs from the coupling in Section 4.3
(`programs/growth/couple.py`).

Not in Lean and not proved by a program: the density statement in the remarks on Theorem 1 (Landau's
theorem), the remark on Jung's theorem in Appendix B, two computational remarks that no proof uses (the
search over borders of six rows, and the projections and second-order correlations of the design with
256 runs), and the numbers taken from the literature in Table 2.

Programs, Lean files and text for results that are not in the paper were removed on 1 December 2026:
the exhaustive searches for 11 and 12 runs, the cyclic designs, the general cube lemma, the statements
on designs with n − 2 columns when (n² − 1)/3 is not squarefree, second proofs of several results, and
Proposition 5 (the condition from the Hasse invariants of rational quadratic forms, proved in Lean with
the p-adic Hilbert symbol of the ATLAS project). The Lean tables of the designs and the Lean checks of
single designs were removed on the same day. All of it is in the history of the repository: everything
up to commit `cbf37e8`, where `programs/removed_from_paper.md` describes the removed results;
Proposition 5 up to commit `1400225`; the second proofs up to commit `904efdf`.
