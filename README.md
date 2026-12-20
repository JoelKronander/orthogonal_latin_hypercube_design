# Orthogonal Latin hypercubes: Lean proofs, designs and programs

*On the maximum number of columns of an orthogonal Latin hypercube: upper bounds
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

## Main results

Entries are in the integer scaling: a column of a design with n runs is a rearrangement of the integers
−(n − 1), −(n − 3), …, n − 1, and S = n(n² − 1)/3 is the squared length of a column.

**Theorem 1 (upper bound).** Let 4 divide n. Then k\*(n) ≤ n − 2, and an OLH(n, n − 2) can exist only if
3(n² − 1) is a sum of two squares of integers.

So k\*(n) ≤ n − 3 for every n ≡ 0 or 8 (mod 12), and for all multiples of 4 outside a set of density zero.
The first multiples of 4 that the theorem does not exclude are 4, 16, 28, 40, 52 and 88.

**Theorem 2 (exact values).** k\*(16) = 14, k\*(28) = 26, k\*(40) = 38 and k\*(52) = 50.

**Theorem 3 (powers of two).** Let n = 2^m with m ≥ 2. An orthogonal Latin hypercube with n runs and
n − 2 columns exists if and only if m is a power of 2. For these m an explicit rule gives the design, so
k\*(n) = n − 2 for n = 4, 16, 256, 65536 and every further such n.

**Theorem 4 (distances between runs).** Let D be an OLH(n, k) with k ≤ n − 2. The smallest squared
distance between two runs of D is at most 2kS/n. Equality holds exactly when the runs split into n − k
parts of n/(n − k) runs each on which every column sums to zero. The designs of Theorems 2 and 3 attain
the bound.

**Theorem 5 (designs with n − 2 columns).** Let n ≥ 4 be even, and let (n² − 1)/3 be a squarefree
integer. Then every OLH(n, n − 2) attains the bound of Theorem 4: its runs split into two parts of n/2
runs on which every column sums to zero.

In the repository and not printed in the paper: k\*(13) = 9, k\*(29) = 26, k\*(33) = 30 and
k\*(53) = 50.

How these are checked: Theorems 1, 4 and 5 and all the upper bounds are proved in Lean. The designs are
tables, and a program checks each of them against the definition. For Theorem 3, Lean proves the "if and
only if" and builds the design by an earlier form of the rule; the form that the paper prints is checked
by a program for 4, 16 and 256 runs. "The results in Lean" below has the details.

### The designs

The designs with the largest possible number of columns, k\*(n):

| Runs n | Columns | Most columns published before | From | Design |
|---|---|---|---|---|
| 16 | 14 | 12 | Theorem 2 | [`olh16_14.txt`](designs/olh16_14.txt) |
| 28 | 26 | 8 | Theorem 2 | [`olh28_26.txt`](designs/olh28_26.txt) |
| 40 | 38 | 20 | Theorem 2 | [`olh40_38.txt`](designs/olh40_38.txt) |
| 52 | 50 | 6 | Theorem 2 | [`olh52_50.txt`](designs/olh52_50.txt) |
| 256 | 254 | 248 | Theorem 3 | [`olh256_254_rule.txt`](designs/olh256_254_rule.txt) |
| 13 | 9 | 8 | repository | [`olh13_9.txt`](designs/olh13_9.txt) |
| 29 | 26 | 8 | repository | [`olh29_26.txt`](designs/olh29_26.txt) |
| 33 | 30 | 16 | repository | [`olh33_30.txt`](designs/olh33_30.txt) |
| 53 | 50 | 6 | repository | [`olh53_50.txt`](designs/olh53_50.txt) |

The published numbers are the largest that we found in the literature; [`designs/README.md`](designs/README.md)
names the sources. The file for 256 runs has the design of the earlier form of the rule;
`programs/rule/pairing_rule.py` builds the design of the form that the paper prints. In all, the
repository has a design with more columns than the published ones for 42 run sizes, 38 of them from 11
to 61 runs; the table in [`designs/README.md`](designs/README.md) lists them with their upper bounds.

The four designs of Theorem 2 have the form

```text
        A        B
X =   -Bᵀ       Aᵀ
      border rows
```

where A and B are the circulant matrices with first rows a and b (row i is the first row rotated i places
to the right), and a border row (v, w) has v in each of the first q columns and w in each of the last q:

```text
n = 16, k = 14, q = 7
a = [-13, 3, 7, 9, -3, -9, -7]
b = [1, 5, -11, 15, -5, -15, 11]
border = [(1, 13), (13, -1)]

n = 28, k = 26, q = 13
a = [-21, 1, -25, -1, -15, 25, 15, -13, 13, 27, -27, 3, -3]
b = [9, -17, 19, 17, 23, -19, -23, -11, 11, 5, -5, 7, -7]
border = [(9, 21), (21, -9)]

n = 40, k = 38, q = 19
a = [-25, -31, 29, 27, -9, -5, -39, 35, 5, 9, 7, 39, -7, 17, -17, -27, -29, -35, 31]
b = [21, -33, 15, -3, 1, 37, -23, -13, -37, -1, -19, 23, 19, -11, 11, 3, -15, 13, 33]
border = [(21, 25), (25, -21)]

n = 52, k = 50, q = 25
a = [-41, -23, 51, -33, -5, -31, 39, 3, 31, -39, 33, 23, -51, 15, 13, -13, 49, 43, -15, -43, -21, -49, -3, 5, 21]
b = [11, -17, 1, 27, -25, -1, 29, 9, 45, -7, -9, 25, -29, 35, -19, -37, -47, -45, -27, 37, 17, 7, -35, 47, 19]
border = [(11, 41), (41, -11)]
```

For example, the design with 16 runs and 14 columns (rows are runs, columns are factors):

```text
 -13    3    7    9   -3   -9   -7    1    5  -11   15   -5  -15   11
  -7  -13    3    7    9   -3   -9   11    1    5  -11   15   -5  -15
  -9   -7  -13    3    7    9   -3  -15   11    1    5  -11   15   -5
  -3   -9   -7  -13    3    7    9   -5  -15   11    1    5  -11   15
   9   -3   -9   -7  -13    3    7   15   -5  -15   11    1    5  -11
   7    9   -3   -9   -7  -13    3  -11   15   -5  -15   11    1    5
   3    7    9   -3   -9   -7  -13    5  -11   15   -5  -15   11    1
  -1  -11   15    5  -15   11   -5  -13   -7   -9   -3    9    7    3
  -5   -1  -11   15    5  -15   11    3  -13   -7   -9   -3    9    7
  11   -5   -1  -11   15    5  -15    7    3  -13   -7   -9   -3    9
 -15   11   -5   -1  -11   15    5    9    7    3  -13   -7   -9   -3
   5  -15   11   -5   -1  -11   15   -3    9    7    3  -13   -7   -9
  15    5  -15   11   -5   -1  -11   -9   -3    9    7    3  -13   -7
 -11   15    5  -15   11   -5   -1   -7   -9   -3    9    7    3  -13
   1    1    1    1    1    1    1   13   13   13   13   13   13   13
  13   13   13   13   13   13   13   -1   -1   -1   -1   -1   -1   -1
```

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

## How to cite

[`CITATION.cff`](CITATION.cff) has the reference; on GitHub, "Cite this repository" in the side bar shows
it in BibTeX and APA form.

## License and disclaimer

Everything in this repository, the paper included, is licensed under the Apache License, Version 2.0:
see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). You may use, copy, change and share it under the terms
of that license, which ask you to keep the license and the notice with it and to mark the files that you
changed. It is provided "as is", without warranties or conditions of any kind, and to the extent that
the law allows, the author is not liable for damages that arise from it or from its use (Sections 7
and 8 of the license).
