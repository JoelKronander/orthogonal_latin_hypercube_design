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
| [`designs/`](designs/) | The designs, one text file for each; `check_designs.py`, which checks all of them against the definition with exact integers; and [`METRICS.md`](designs/METRICS.md), written by `metrics.py`, with space-filling measures of every design (distances, MaxPro, second-order correlations, two-column projections), and [`COMPARISON.md`](designs/COMPARISON.md), which compares the designs with n − 2 columns with Latin hypercubes optimised for space filling. |
| [`programs/`](programs/) | The programs that found the designs, that check what the paper says about single designs, and that draw the figures. `programs/README.md` has one line for each. |
| [`paper/`](paper/) | The LaTeX source of the paper. `latexmk -pdf olh.tex` in that folder builds it; the figures are read from `programs/`. |

## How to check

```sh
python3 designs/check_designs.py      # every design file against the definition, exact integers, a few seconds
python3 designs/check_olh.py designs/olh52_50.txt   # one design file against the definition, the short version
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
`lean/check_output.txt` has the 54 printed statements and their axioms. The compiled proofs were also
replayed through the Lean kernel and checked by two independent checkers, and `lean/Examples.lean`
applies the theorems at concrete run sizes; `lean/README.md` has the details.

## The results in Lean

| Result | Lean theorem | File |
|---|---|---|
| Section 3: Theorem 1 (if 4 divides n, then k\*(n) ≤ n − 2, and n − 2 columns only if 3(n² − 1) is a sum of two squares); the completion lemma; k\*(n) ≤ n − 3 for n ≡ 5 (mod 8), k\*(13) ≤ 9 and k\*(33) ≤ 30 | `theorem1`, `completion_lemma`, `theorem1_mod_twelve`, `sum_of_two_squares_equivalent`, `five_mod_eight_bound`, `thirteen_runs_bound`, `thirty_three_runs_bound` | `lean/Theorem1.lean` |
| Not in the paper: the conditions for every odd run size that the completion lemma gives | `odd_table`, `odd_classes`, `completion_lemma_pair`, `prime_divisor_bound` | `lean/OddBounds.lean` |
| Theorem 2, the upper bounds: k\*(13) ≤ 9, k\*(16) ≤ 14, k\*(28) ≤ 26, k\*(29) ≤ 26, k\*(33) ≤ 30, k\*(40) ≤ 38, k\*(52) ≤ 50, k\*(53) ≤ 50; Proposition 1 | `theorem2_upper`, `proposition1` | `lean/Theorem2.lean` |
| Theorem 3: the powers of two; Proposition 2 | `theorem3_a`, `theorem3_b`, `proposition2_levels`, `proposition2_inner_product` | `lean/Theorem3.lean` |
| Theorem 4: the distances between runs; Corollary 1; Proposition 3: the second-order effects | `theorem4_bound`, `theorem4_classes`, `theorem4_equality`, `corollary1`, `proposition3_cubes`, `proposition3_bound`, `proposition3_equality` | `lean/Theorem4.lean` |
| Proposition 4: the distances in a design with n − 2 columns; Theorem 5: such a design has two parts when (n² − 1)/3 is squarefree | `proposition4`, `proposition4_two_cases`, `proposition4_28`, `theorem5`, `theorem5_attains`, `theorem5_columns`, `theorem5_run_sizes`, `theorem5_52` | `lean/Theorem5.lean` |
| The general remarks of the paper that are checked, among them the statements behind the grid designs and the upper bounds of the table of `designs/README.md` | `grid_designs_equations`, `grid_designs_congruence`, `grid_designs_columns`, `grid_designs_distance`, `table_upper_bounds` and others | `lean/Remarks.lean` |

Not in Lean, and checked by programs with exact integer arithmetic: the designs
(`designs/check_designs.py`), the grid designs
(`programs/two_circulant/grid_family.py`), the distances between the runs of the designs of Section 5
(`programs/distances/distances.py`), the second-order correlations of Section 4.1
(`programs/second_order/second_order.py`), and the projections and second-order correlations of the
design with 256 runs of Section 4.2 (`programs/rule/sanity256.py`).

Not in Lean and not proved by a program: the density statement in Section 3 (Landau's theorem) and the
numbers of columns of published designs.

## Earlier versions

Earlier versions of the paper had more results. Their Lean proofs, programs and designs were removed here
when the paper dropped them, and they are in the history of this repository: what was removed last (four
circulant blocks, the coupling for squares and the runs modulo a prime in Lean, the programs of the
doubling step, the designs as one JSON file) is in commit `b7cc41b`, the Lean proofs of the doubling step
are in `bb6919f`, and the older material is in `cbf37e8`, where `programs/removed_from_paper.md` describes
it. The growth theorem (for every k, all large run sizes that are not congruent to 2 modulo 4 have k
orthogonal columns) was Theorem 4 of the paper until 7 December 2026; its proof, in `lean/Theorem4.lean`
and `lean/Theorem4/` with Lemmas 1 to 4, is in commit `02b915a`, where the two theorems on the distances
between runs are still Theorems 5 and 6. An earlier proof of the growth theorem that used Dirichlet's
theorem on primes in arithmetic progressions, and the descent for the classes 13, 17 and 21 modulo 24 of
Theorem 1, are in `d861213`. Until 11 December 2026 Lean proved Theorem 1 by a longer route than the paper
(a reduction lemma with added coordinates, and a descent for each residue class) and Theorem 3 (b) by
halving m, and `programs/upper_bounds/printed_proof_check.py` checked the steps of the printed proofs on
examples; these are in commit `cf9e9cb`. Since then the Lean proofs follow the printed ones. Until
12 December 2026 Theorem 1 of the paper was a table with conditions for every odd run size, proved with a
parity test and an argument with three vectors of a plane; that version of the paper is in commit
`e537193`, and the table is now in `lean/OddBounds.lean`, outside the paper.
