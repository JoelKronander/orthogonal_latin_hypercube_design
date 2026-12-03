# Orthogonal Latin hypercubes: Lean proofs, designs and programs

Files for the paper *On the maximum number of columns of an orthogonal Latin hypercube: upper bounds
and designs that attain them* (Joel Kronander).

An orthogonal Latin hypercube OLH(n, k) is an n × k matrix in which every column is a rearrangement of the
n equally spaced levels and every two different columns have inner product 0. k\*(n) is the largest k for
which one exists.

## What is here

| Folder | Contents |
|---|---|
| [`lean/`](lean/) | The Lean 4 proofs of the theorems, propositions, lemmas and corollary of the paper. Lean has no designs: they are checked by programs. [`lean/README.md`](lean/README.md) has the table from the statements of the paper to the Lean theorems. |
| [`designs/`](designs/) | The designs of the paper as text and JSON files; `check_designs.py`, which checks all of them against the definition with exact integers; and [`METRICS.md`](designs/METRICS.md), written by `metrics.py`, with space-filling measures of every design (distances, MaxPro, second-order correlations, two-column projections), and [`COMPARISON.md`](designs/COMPARISON.md), which compares the designs with n − 2 columns with Latin hypercubes optimised for space filling. |
| [`programs/`](programs/) | The programs that found the designs, that check what the paper says about single designs, and that draw the figures. `programs/README.md` has one line for each. |

## How to check

```sh
python3 designs/check_designs.py      # every design file against the definition, exact integers, a few seconds
python3 designs/metrics.py --check    # the measures of designs/METRICS.md, computed again (numpy, one minute)
python3 programs/rule/check_pow2_n4.py   # designs with n − 4 columns for 2^m runs, a remark of Section 4.2 (numpy, 5 s)
cd lean && ./build.sh                 # all Lean proofs: downloads Mathlib (about 6 GB), then a few minutes
```

The two checks divide the work. Lean proves the theorems, with the upper bounds and the constructions.
A design is a finite table, and the Python program checks the tables: that each design in `designs/`
is an orthogonal Latin hypercube, that each design from circulant blocks is the array of Proposition 1,
or of four circulant blocks, for its sequences, and that every entry of the column "Our designs" of the
table in `designs/README.md` has its design. Lean has no designs: for Theorem 2 it has
the upper bounds, and the designs are checked by `designs/check_designs.py`.

Lean 4.36.0 with Mathlib v4.36.0. No file contains `sorry` or `native_decide`, and every theorem depends
only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
`lean/check_output.txt` has the 56 printed statements and their axioms. The compiled proofs were also
replayed through the Lean kernel and checked by two independent checkers, and `lean/Examples.lean`
applies the theorems at concrete run sizes; `lean/README.md` has the details.

## The results in Lean

| Result | Lean theorem | File |
|---|---|---|
| Theorem 1: the upper bounds; the reduction lemma | `reduction_lemma`, `theorem1_a`, `theorem1_a_sum_of_two_squares`, `theorem1_a_equivalent`, `theorem1_a_mod_twelve`, `theorem1_b` | `lean/Theorem1.lean` |
| Theorem 2, the upper bounds: k\*(16) ≤ 14, k\*(28) ≤ 26, k\*(29) ≤ 26, k\*(40) ≤ 38, k\*(52) ≤ 50; Proposition 1 | `theorem2_upper`, `proposition1` | `lean/Theorem2.lean` |
| Theorem 3: the powers of two; Proposition 2 | `theorem3_a`, `theorem3_b`, `proposition2_levels`, `proposition2_inner_product` | `lean/Theorem3.lean` |
| Theorem 4: growth; Lemmas 1 to 4 | `theorem4_a`, `theorem4_b`, `theorem4_c`, `lemma1` to `lemma4` | `lean/Theorem4.lean` |
| Theorem 5: the distances between runs; Corollary 1 | `theorem5_bound`, `theorem5_classes`, `theorem5_equality`, `corollary1` | `lean/Theorem5.lean` |
| Theorem 6: designs with n − 2 columns have two classes when (n² − 1)/3 is squarefree | `theorem6`, `theorem6_attains`, `theorem6_columns`, `theorem6_run_sizes`, `theorem6_52` | `lean/Theorem6.lean` |
| The general remarks of the paper that are checked, among them the statements behind the grid designs | `grid_designs_equations`, `grid_designs_congruence`, `grid_designs_columns`, `grid_designs_distance` and others | `lean/Remarks.lean` |
| Statements that the paper does not use: four circulant blocks, the upper bounds of the table of `designs/README.md`, remarks of earlier versions of the paper | `four_blocks`, `four_blocks_distance`, `table_upper_bounds` and three more | `lean/Further.lean` |

Not in Lean, and checked by programs with exact integer arithmetic: the designs
(`designs/check_designs.py`), the grid designs
(`programs/two_circulant/grid_family.py`), the distances between the runs of the designs of Section 5
(`programs/distances/distances.py`), the second-order correlations of Section 4.1
(`programs/second_order/second_order.py`), and the projections and second-order correlations of the
design with 256 runs of Section 4.2 (`programs/rule/sanity256.py`).

Not in Lean and not proved by a program: the density statement in the remarks on Theorem 1 (Landau's
theorem) and the numbers of columns of published designs.

On 2 December 2026 four remarks were added, each with its Lean statement in `lean/Remarks.lean`: the
reduction lemma holds for rational matrices whose columns are mutually orthogonal, have squared length S
and sum to zero, and for such matrices the condition of Theorem 1 (a) is also sufficient
(`rational_reduction_lemma`, `rational_matrices_iff`); k\*(2^m) ≤ 2^m − 3 when m is not a power of 2
(`powers_of_two_upper`); and the general form behind the classes modulo 24 of Theorem 1 (b), with
k\*(125) ≤ 121 (`prime_divisor_bound`, `prime_divisor_125`).

On 1 December 2026 the paper was shortened. It no longer has the proposition on four circulant blocks,
the comparison of all our designs with the published ones (now the table in `designs/README.md`), the
design with 11 runs, the coupling for squares, the doubling step in matrix form, the runs modulo a prime
and the second proof of Theorem 5 by Jung's theorem. Their designs and programs are still here, and
their Lean statements are in `lean/Further.lean`, except for the doubling step.

Later on 1 December 2026 the paper was shortened again. It no longer has the doubling step (Proposition 4
and Theorem 3 (b) of the earlier version, with the designs for 32 and 512 runs), the designs with n − 4
columns from four blocks of sequences (Proposition 5, Table 2 and Theorem 3 (d)), and the proposition on
grid designs, which is now a remark of Section 4.1. So Proposition 3 became Proposition 2, and Theorem 3 (c)
became Theorem 3 (b). The designs and the programs are still here, and since 2 December 2026 a remark of Section 4.2 names the
designs with n − 4 columns for 32 to 4096 runs. The Lean proofs of the doubling step
(`Theorem3/Plus.lean`, `Theorem3/Doubling.lean`, `Theorem5/PowersOfTwo.lean`) were removed, because nothing
else uses them; they are in the history of the repository up to commit `bb6919f`.

Programs, Lean files and text for results that are not in the paper were removed on 1 December 2026:
the exhaustive searches for 11 and 12 runs, the cyclic designs, the general cube lemma, the statements
on designs with n − 2 columns when (n² − 1)/3 is not squarefree, second proofs of several results, and
Proposition 5 (the condition from the Hasse invariants of rational quadratic forms, proved in Lean with
the p-adic Hilbert symbol of the ATLAS project). The Lean tables of the designs and the Lean checks of
single designs were removed on the same day. All of it is in the history of the repository: everything
up to commit `cbf37e8`, where `programs/removed_from_paper.md` describes the removed results;
Proposition 5 up to commit `1400225`; the second proofs up to commit `904efdf`.
