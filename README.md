# Orthogonal Latin hypercubes: Lean proofs, designs and programs

Files for the paper *On the maximum number of columns of an orthogonal Latin hypercube: upper bounds
and designs that attain them* (Joel Kronander).

An orthogonal Latin hypercube OLH(n, k) is an n × k matrix in which every column is a rearrangement of the
n equally spaced levels and every two different columns have inner product 0. k\*(n) is the largest k for
which one exists.

**The paper:** [`paper/olh.pdf`](paper/olh.pdf) (15 pages, 12 December 2026).

## About this project

This is a hobby project of the author. It is likely of limited practical use in statistics, but the
author had fun making it. The paper has not been peer reviewed. It may contain errors, and nothing here
is guaranteed to be correct.

You are welcome to build on this work. If you find an error in a proof, in a program or in a design,
please open an issue or a pull request: such reports are very welcome.

## The open conjecture

The paper leaves its main conjecture open.

**Conjecture 1.** Let n be divisible by 4. If 3(n² − 1) is a sum of two squares, then k\*(n) = n − 2.

Theorem 1 of the paper shows that the condition is necessary for n − 2 columns; the conjecture says that
it is also sufficient. It holds at 16, 28, 40 and 52 runs (Theorem 2) and for n = 2^m runs with m a power
of 2 (Theorem 3). The smallest open case is 88 runs: is there an orthogonal Latin hypercube with 88 runs
and 86 columns? A proof, a counterexample, or a design for one more run size would be progress.

## What is here

| Folder | Contents |
|---|---|
| [`lean/`](lean/) | The Lean 4 proofs of the theorems, the propositions and the completion lemma of the paper, and of statements that the paper mentions without printing them. Lean has no designs: they are checked by programs. [`lean/README.md`](lean/README.md) has the table from the statements of the paper to the Lean theorems. |
| [`designs/`](designs/) | The designs, one text file for each; `check_designs.py`, which checks all of them against the definition with exact integers; and [`METRICS.md`](designs/METRICS.md), written by `metrics.py`, with space-filling measures of every design (distances, MaxPro, second-order correlations, two-column projections), and [`COMPARISON.md`](designs/COMPARISON.md), which compares the designs with n − 2 columns with Latin hypercubes optimised for space filling. |
| [`programs/`](programs/) | The programs that found the designs, that check what the paper says about single designs, and that draw the figure. `programs/README.md` has one line for each. |
| [`paper/`](paper/) | The paper, [`olh.pdf`](paper/olh.pdf), and its LaTeX source. `latexmk -pdf olh.tex` in that folder builds it; the figure is read from `programs/simplex`. |

## How to check

```sh
python3 designs/check_designs.py      # every design file against the definition, exact integers, a few seconds
python3 designs/check_olh.py designs/olh52_50.txt   # one design file against the definition, the short version
python3 designs/metrics.py --check    # the measures of designs/METRICS.md, computed again (numpy, one minute)
python3 programs/rule/pairing_rule.py    # the rule of Section 4.2 as printed, for 4, 16 and 256 runs (numpy, a few seconds)
python3 programs/rule/check_pow2_n4.py   # designs with n − 4 columns for 2^m runs, not in the paper (numpy, 5 s)
cd lean && ./build.sh                 # all Lean proofs: downloads Mathlib (about 6 GB), then a few minutes
```

The two checks divide the work. Lean proves the theorems, with the upper bounds and the constructions; for Theorem 3 (a) it proves that
the design exists, by an earlier form of the rule than the one printed (`lean/README.md`).
A design is a finite table, and the Python program checks the tables: that each design in `designs/`
is an orthogonal Latin hypercube, that each design from circulant blocks is the array of Proposition 1,
or of four circulant blocks, for its sequences, and that every entry of the column "Our designs" of the
table in `designs/README.md` has its design. Lean has no designs: for Theorem 2 it has
the upper bounds, and the designs are checked by `designs/check_designs.py`.

Lean 4.36.0 with Mathlib v4.36.0. No file contains `sorry` or `native_decide`, and every theorem depends
only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
`lean/check_output.txt` has the 55 printed statements and their axioms. The compiled proofs were also
replayed through the Lean kernel and checked by two independent checkers, and `lean/Examples.lean`
applies the theorems at concrete run sizes; `lean/README.md` has the details.

## The results in Lean

| Result | Lean theorem | File |
|---|---|---|
| Section 3: Theorem 1 (if 4 divides n, then k\*(n) ≤ n − 2, and n − 2 columns only if 3(n² − 1) is a sum of two squares); the completion lemma | `theorem1`, `completion_lemma`, `theorem1_mod_twelve`, `sum_of_two_squares_equivalent` | `lean/Theorem1.lean` |
| Theorem 2, the upper bounds: k\*(16) ≤ 14, k\*(28) ≤ 26, k\*(40) ≤ 38, k\*(52) ≤ 50; Proposition 1 | `theorem2_upper`, `proposition1` | `lean/Theorem2.lean` |
| Theorem 3: the powers of two (part (a) for an earlier form of the rule than the one printed); Proposition 2 | `theorem3_a`, `theorem3_b`, `proposition2_levels` | `lean/Theorem3.lean` |
| Theorem 4: the distances between runs | `theorem4_bound`, `theorem4_classes`, `theorem4_equality` | `lean/Theorem4.lean` |
| Proposition 3: the distances in a design with n − 2 columns; Theorem 5: such a design has two parts when (n² − 1)/3 is squarefree | `proposition3`, `proposition3_two_cases`, `proposition3_28`, `theorem5`, `theorem5_attains`, `theorem5_columns`, `theorem5_run_sizes`, `theorem5_52` | `lean/Theorem5.lean` |
| The general remarks of the paper that are checked, and the upper bounds of the table of `designs/README.md` | `rational_matrices_iff`, `border_iff`, `circulant_blocks_border`, `table_upper_bounds` and others | `lean/Remarks.lean` |
| Mentioned in the paper, not printed: the upper bounds for odd run sizes, among them k\*(13) ≤ 9, k\*(29) ≤ 26, k\*(33) ≤ 30, k\*(53) ≤ 50 | `four_odd_run_sizes`, `five_mod_eight_bound`, `thirteen_runs_bound`, `thirty_three_runs_bound`, `odd_table`, `odd_classes` | `lean/OddBounds.lean` |
| Mentioned in the paper, not printed: two further statements on distances (a design attains the bound of Theorem 4 only if 2(n − k) divides n; the bound for second-order terms) | `distance_corollary`, `second_order_bound`, `second_order_equality` | `lean/FurtherDistances.lean` |

Not in Lean, and checked by programs with exact integer arithmetic: the designs
(`designs/check_designs.py`), the designs of the rule of Section 4.2 in the printed form, for 4, 16 and
256 runs (`programs/rule/pairing_rule.py`), and the distances between the runs of the designs of
Section 5 (`programs/distances/distances.py`).

Not in Lean and not proved by a program: the density statement in Section 3 (Landau's theorem) and the
numbers of columns of published designs.

## License and disclaimer

Everything in this repository, the paper included, is licensed under the Apache License, Version 2.0:
see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). You may use, copy, change and share it under the terms
of that license, which ask you to keep the license and the notice with it and to mark the files that you
changed. It is provided "as is", without warranties or conditions of any kind, and to the extent that
the law allows, the author is not liable for damages that arise from it or from its use (Sections 7
and 8 of the license).
