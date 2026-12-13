# Designs

Every file `olh<n>_<k>.txt` or `olh<n>_<k>_<tag>.txt` holds one design with n runs and k columns: rows are
runs, columns are factors. Entries are in the integer scaling of the paper: the levels of an n-run design
are the integers −(n−1), −(n−3), …, n−1 (twice the centred levels).

| File | Contents | Paper |
|---|---|---|
| `olh16_14.txt`, `olh28_26.txt`, `olh29_26.txt`, `olh33_30.txt`, `olh40_38.txt`, `olh52_50.txt`, `olh53_50.txt` | The four designs of Theorem 2 (16, 28, 40 and 52 runs) and three of the four designs for odd run sizes that Section 4.1 mentions (29, 33 and 53 runs), all from two circulant blocks with a border; those with 16, 28, 40 and 53 runs are grid designs. Those with 16, 28 and 40 runs were found by `programs/two_circulant/grid_family.c`. The design with 53 runs is a grid design modulo 53: centred border `(6, -21), (-21, -6), (0, 0)`, $a_t + i b_t = (2 - 7 i)(x_t + i y_t)$ in centred levels, $I = 23 \pmod{53}$ | Theorem 2 and Appendix A (16, 28, 40, 52 runs); Section 4.1 (29, 33, 53 runs) |
| `olh15_10.txt`, `olh19_14.txt`, `olh23_18.txt`, `olh24_18.txt`, `olh25_20.txt`, `olh27_22.txt`, `olh31_26.txt`, `olh35_30.txt`, `olh36_30.txt`, `olh37_30.txt` | The ten further designs from two circulant blocks with a border; `olh31_26.txt` reaches one column short of the bound of `../lean/OddBounds.lean`, and `olh35_30.txt` (mod 5), `olh36_30.txt` (mod 10) and `olh37_30.txt` (mod 37) come from generalized Gaussian-integer grids $a_t - i b_t = (u + i v)(x_t + i y_t)$ | Not in the paper; the table below |
| `olh16_14_2.txt`, `olh28_26_2.txt`, `olh40_38_2.txt` to `olh40_38_5.txt` | One more design with 16 runs, one more with 28 runs and four more with 40 runs, found earlier by search over all designs of Proposition 1; they are not grid designs | Not in the paper |
| `olh52_50_grid.txt` | Grid design with 52 runs and 50 columns, border `(11, 41)`, $e + g i = 5 + 9 i$, $I = 23 \pmod{53}$ (largest second-order correlation `0.5368`, pure quadratic `0.3178`) | Not in the paper |
| `olh17_12.txt`, `olh20_12.txt`, `olh21_12.txt`, `olh32_28.txt`, `olh39_32.txt`, `olh41_36.txt`, `olh43_36.txt`, `olh44_36.txt`, `olh45_36.txt`, `olh47_40.txt`, `olh48_40.txt`, `olh49_40.txt`, `olh51_44.txt`, `olh55_48.txt`, `olh56_52.txt`, `olh57_52.txt`, `olh59_48.txt`, `olh60_52.txt`, `olh61_52.txt` | The 19 designs from four circulant blocks in the Goethals–Seidel array with a border, 17 to 61 runs; among them the design with 56 runs and 52 columns, which is one column below the upper bound | Not in the paper; the table below |
| `sequences.txt` | The sequences and the borders of the designs from circulant blocks, in the notation of Proposition 1 of the paper; the file describes the array of four blocks. The paper prints those of Theorem 2 | Section 4.1, Appendix A |
| `olh16_14_rule.txt`, `olh256_254_rule.txt` | The designs of Theorem 3 (a) for 16 and 256 runs (output of `programs/rule/rule.py 4 FILE` and `8 FILE`; for 256 runs τ⁷ = τ⁶ + τ³ + τ + 1) | Section 4.2 |
| `olh32_28_rule.txt`, `olh512_508_rule.txt` | The rule with one more factor, for 32 and 512 runs and n − 4 columns (output of `programs/rule/rule_plus.py 2 1` and `3 1`) | Not in the paper |
| `olh128_124_rule.txt` | 128 runs, 124 columns, from three sequences in an array of four blocks (output of `programs/rule/check_pow2_n4.py --export 7`; the program checks that the file is this design). Every two runs are at squared distance 1354328 or 1398016, so it attains the bound of Theorem 4 | Not in the paper |
| `olh64_60_rule.txt` | 64 runs, 60 columns, from a pair of sequences with Gaussian-integer weights (output of `programs/rule/cito.py 6 3000`). `programs/rule/check_pow2_n4.py` builds a design with the same sequences and other shifts | Not in the paper |
| `olh11_8.txt` | 11 runs, 8 columns. We did not find a design with these numbers in the literature; Evangelaras (2016) searched the designs with 11 runs that have a run at the centre and found none with 8 columns, and this design has no such run | Not in the paper |
| `olh13_9.txt` | 13 runs, 9 columns, attaining the upper bound `thirteen_runs_bound` of `../lean/OddBounds.lean` and settling k\*(13) = 9 (the smallest open value in the literature; previous maximum was 8 columns by Evangelaras 2016). Found in the high-Latin-line tail of the mass-certified Orthogonal Grassmannian OG(5, 11, 𝔽₁₃) search (`../programs/upper_bounds/olh13_9_check.cpp`) and machine-checked in Lean 4 (`kstar_13` in `../lean/ExactKStar.lean`) | Section 4.1 (one sentence) |
| `olh12_8.txt`, `olh13_8.txt` | 12 runs and 13 runs, 8 columns. Designs with these numbers are published (Georgiou 2009; Evangelaras 2016) | Not in the paper |
| `olh4_2.txt`, `olh5_2.txt`, `olh7_3.txt`, `olh8_4.txt`, `olh9_5.txt` | Exact k\*(n)-attaining designs for 4, 5, 7, 8 and 9 runs (2, 2, 3, 4 and 5 columns); `olh4_2.txt` is Figure 1, `olh5_2.txt` and `olh7_3.txt` match the bounds of `../lean/OddBounds.lean` (Prescott 2009), and `olh8_4.txt`, `olh9_5.txt` match `../programs/upper_bounds/olh8_5_check.cpp` and `olh9_6_check.cpp` | Section 3, Figure 1 |

## Checking

```sh
python3 check_designs.py
```

needs Python 3 only and takes a few seconds. With exact integer arithmetic it checks that

1. every design satisfies the definition of Section 2: every column is a rearrangement of the n levels,
   and every two different columns have inner product 0;
2. every design from circulant blocks is the array of Proposition 1, or the Goethals–Seidel array of
   four circulant blocks, for its sequences and its border in `sequences.txt`;
3. every row of the table below with an entry in the column "Our designs" has a design with these
   numbers of runs and columns here.

To check a single file, `python3 check_olh.py olh52_50.txt` is the short version: about twenty lines that
read one design and test the definition, and nothing else.

`designs.py` reads the files; the programs in `../programs` use it.

The designs are not in the Lean files. Lean has the proofs: the upper bounds, the general
constructions and, for Theorem 3, a design for every run size 2^m with m a power of 2, given by a rule
(an earlier form of the rule than the one that the paper prints; see `../lean/README.md`).
This program is the check of the designs of Theorem 2. The designs of Theorem 3 in the printed form of
the rule are checked by `../programs/rule/pairing_rule.py` for 4, 16 and 256 runs. The designs with
n − 4 columns for 2^m runs, which are not in the paper, are checked by `../programs/rule/check_pow2_n4.py`.
What the paper says about single designs beyond the definition, the distances between their runs, is
checked by `../programs/distances/distances.py`. Further programs in `../programs` check properties
that the paper does not state: the grid designs (`two_circulant/grid_family.py`), the second-order
correlations (`second_order/second_order.py`) and the projections of a design with 256 runs
(`rule/sanity256.py`).

## Measures of the designs

[`METRICS.md`](METRICS.md) has, for every design of this folder, how well its runs fill the space: the
smallest distance between two runs against the bound of Theorem 4 of the paper, the smallest L1 distance,
the MaxPro criterion of Joseph, Gul and Ba (2015) and its ratio to random Latin hypercubes, the largest
correlation between a column and a second-order term, and how two columns fill a grid. `metrics.py` writes
the file:

```sh
python3 metrics.py            # computes the measures and writes METRICS.md (numpy, about one minute)
python3 metrics.py --check    # computes them again and compares with METRICS.md
python3 metrics.py olh28_26   # the measures of the designs whose name contains olh28_26
```

Orthogonality alone does not make a design fill the space: the designs with n − 2 columns attain the
distance bound and are better than random Latin hypercubes on MaxPro, and several designs with fewer
columns are much worse than random ones. `METRICS.md` names the designs that do well on both.

[`COMPARISON.md`](COMPARISON.md) puts the designs with n − 2 columns for 16, 28, 40 and 52 runs next to
Latin hypercubes of the same size that are optimised for the MaxPro criterion, for the smallest distance
(maximin) and for the centred discrepancy (scipy), and the designs of the rule next to the orthogonal
Latin hypercube of Sun, Liu and Lin (2009) with the same number of runs.
`../programs/compare/compare.py` writes it. The optimised designs come from our own simulated annealing,
not from the R packages of the cited papers.

## Our designs and the published ones

The paper prints the four designs of Theorem 2 and compares them, and the designs of Section 4.2, with
the published ones (its Table 1). This table is the full comparison, for every run size up to 61 that is
not congruent to 2 modulo 4, and for 64, 128, 256 and 512 runs. A dash means that we have no design with
more columns than the published one.

| Runs n | Most columns published | Our designs | Upper bound | k\*(n) where known |
|---|---|---|---|---|
| 4 | 2 | – | 2 | 2 |
| 5 | 2 | – | 2 | 2 |
| 7 | 3 | – | 3 | 3 |
| 8 | 4 | – | 4 | 4 |
| 9 | 5 | – | 5 | 5 |
| 11 | 7 | 8 | 8 | 8 |
| 12 | 8 | – | 8 | 8 |
| 13 | 8 | 9 | 9 | 9 |
| 15 | 8 | 10 | 11 |  |
| 16 | 12 | 14 | 14 | 14 |
| 17 | 8 | 12 | 13 |  |
| 19 | 6 | 14 | 16 |  |
| 20 | 6 | 12 | 17 |  |
| 21 | 6 | 12 | 17 |  |
| 23 | 6 | 18 | 19 |  |
| 24 | 12 | 18 | 21 |  |
| 25 | 12 | 20 | 24 |  |
| 27 | 12 | 22 | 25 |  |
| 28 | 8 | 26 | 26 | 26 |
| 29 | 8 | 26 | 26 | 26 |
| 31 | 8 | 26 | 27 |  |
| 32 | 24 | 28 | 29 |  |
| 33 | 16 | 30 | 30 | 30 |
| 35 | 6 | 30 | 32 |  |
| 36 | 6 | 30 | 33 |  |
| 37 | 6 | 30 | 33 |  |
| 39 | 6 | 32 | 35 |  |
| 40 | 20 | 38 | 38 | 38 |
| 41 | 20 | 36 | 37 |  |
| 43 | 8 | 36 | 40 |  |
| 44 | 8 | 36 | 41 |  |
| 45 | 8 | 36 | 41 |  |
| 47 | 8 | 40 | 43 |  |
| 48 | 24 | 40 | 45 |  |
| 49 | 24 | 40 | 48 |  |
| 51 | 6 | 44 | 48 |  |
| 52 | 6 | 50 | 50 | 50 |
| 53 | 6 | 50 | 50 | 50 |
| 55 | 6 | 48 | 51 |  |
| 56 | 8 | 52 | 53 |  |
| 57 | 8 | 52 | 55 |  |
| 59 | 8 | 48 | 57 |  |
| 60 | 8 | 52 | 57 |  |
| 61 | 8 | 52 | 57 |  |
| 64 | 48 | 60 | 61 |  |
| 128 | 96 | 124 | 125 |  |
| 256 | 248 | 254 | 254 | 254 |
| 512 | 496 | 508 | 509 |  |

**Published designs.** The maxima of Prescott (2009) for 5 to 9 runs; Evangelaras (2016) for 11, 13 and
15 runs; Georgiou (2009) for 12; Steinberg and Lin (2006) for 16 and 256; Sun, Liu and Lin (2009) for 17
and 33; Georgiou and Efthimiou (2014) for 24, 40, 41 and 48; Lin, Mukerjee and Tang (2009) for 25 and 49;
Sun and Tang (2017) for 27, 32, 64, 128 and 512, the last three as listed by Deng, Kang and Lin (2025,
Table 3); Singh and Kumar (2025) for 28, 29, 31, 43, 44, 45, 47, 56, 57, 59, 60 and 61, who construct designs
with eight columns for n = 8k + s runs with k odd (we have read only the abstract of this chapter). For the
other run sizes the number is the general lower bound of Lin, Bingham, Sitter and Tang
(2010, Theorem 2 and Proposition 3), and we found no published design with more columns. For 12, 13 and
15 runs, where the most reported is 8 columns, the tables of Lin et al. (2010, Table 3), of Lin and Tang
(2015, Table 19.9) and of Deng, Kang and Lin (2025, Table 2) have 6, from the column-by-column search of
Lin (2008). The Latin hypercubes of Butler (2001) for a prime number of runs, which Wang, Xiao and Mandal
(2020) list with the orthogonal ones, are not counted here: they are orthogonal for a trigonometric
regression model (Bingham, Sitter and Tang 2009) but not in the sense of the paper, and for every prime
from 7 to 61 their columns are correlated, with correlations up to 0.11. The paper has the full
references, except these five: Bingham, D., Sitter, R. R. and Tang, B. (2009), Orthogonal and nearly
orthogonal designs for computer experiments, Biometrika 96(1), 51–65; Butler, N. A. (2001), Optimal and
orthogonal Latin hypercube designs for computer experiments, Biometrika 88(3), 847–857; Georgiou, S. D. (2009), Orthogonal Latin hypercube designs from generalized
orthogonal designs, Journal of Statistical Planning and Inference 139, 1530–1540 (cited from Evangelaras
2016); Lin, C. D. (2008),
New developments in designs for computer experiments and physical experiments, PhD thesis, Simon Fraser
University; Wang, H., Xiao, Q. and Mandal, A. (2020), Musings on constructions of optimal Latin hypercube
designs with flexible sizes, arXiv:2010.09154.

**Our designs.** The designs with 11 runs (`olh11_8.txt`) and 13 runs (`olh13_9.txt`); the designs from two circulant blocks for 15,
16, 19, 23, 24, 25, 27, 28, 29, 31, 33, 35, 36, 37, 40, 52 and 53 runs; the designs from four circulant blocks for 17, 20, 21,
39, 41, 43, 44, 45, 47, 48, 49, 51, 55, 56, 57, 59, 60 and 61 runs; the design of
Theorem 3 for 256 runs; the designs from the doubling step for 32 and 512 runs; the designs with n − 4 columns for 64 and 128 runs
(`olh64_60_rule.txt`, `olh128_124_rule.txt`). `check_designs.py` checks that each entry has its design.

**Upper bounds and known values.** The upper bound is that of Theorem 1 of the paper for multiples of 4 and
that of `../lean/OddBounds.lean` for odd run sizes (bounds that the paper does not print; Section 4.1
mentions those for 13, 29, 33 and 53 runs), except at 8, 9, 11 and 12 runs,
where it comes from the exhaustive C++17 verifiers `../programs/upper_bounds/olh8_5_check.cpp` (~0.02 s),
`olh9_6_check.cpp` (~0.24 s; complementing `bound_9` of `lean/TighterBounds.lean`), `olh11_9_check.cpp`
(~0.5 s) together with the independent mass-certified Orthogonal Grassmannian census `olh11_u11_census.cpp`
(~8 s, classifying all 57 inequivalent OLH(11, 8) designs in the universe — none with an all-zero centre
run — and 0 OLH(11, 9)), and `olh12_9_check.cpp` (~2.5 min). `lean/TighterBounds.lean` proves further
upper bounds beyond these up to 200 plus 369, 419, 507 and 659 (with its rules the bounds in Lean equal
the bound of rational quadratic forms at every run size up to 5000, by the computation
`../programs/upper_bounds/rational_bound.py`; this is not proved for all n). Every finite known k\*(n) has a concrete attaining design here (`4, 5, 7, 8,
9, 11, 12, 13, 16, 28, 29, 33, 40, 52, 53, 256`), and `../programs/upper_bounds/verify_kstar.py` verifies
all 16 designs and the fast C++ upper-bound proofs in one command (`--full` adds `--audit` and `olh12_9_check.cpp`).
In Lean: `lean/ExactKStar.lean` formally proves `KStar` (`HasOLH ∧ ColsLe`, zero `sorry`, zero `native_decide`)
for both infinite families (`k*(4m + 2) = 1`, `k*(2^(2^m)) = 2^(2^m) − 2`), for `n = 2, 3, 4, 5, 7, 13`, for the
four values of Theorem 2 and the four values for odd run sizes of Section 4.1 (`theorem2_complete`: `13` from its table, `16, 28, 29, 33, 40, 52, 53` via `proposition1`), and for
`256`, plus the four `HasOLH` witnesses for `8, 9, 11, 12`.

**The borders of the designs from four circulant blocks** have four, seven, eight or eleven rows; they
are listed with the sequences in `sequences.txt`. A border of seven or of eleven rows goes with 0 in the
sequence a and gives n − 7 or n − 11 columns for n ≡ 3 (mod 4).
