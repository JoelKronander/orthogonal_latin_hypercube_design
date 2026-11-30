# Orthogonal Latin hypercubes: Lean proofs, designs and search programs

Files for the paper *On the maximum number of columns of an orthogonal Latin hypercube: upper bounds
and designs that attain them* (Joel Kronander).

An orthogonal Latin hypercube OLH(n, k) is an n × k matrix in which every column is a rearrangement of the
n equally spaced levels and every two different columns have inner product 0. k\*(n) is the largest k for
which one exists.

## What is here

| Folder | Contents |
|---|---|
| [`lean/`](lean/) | The Lean 4 files that check the designs and part of the proofs. `lean/README.md` says which theorem of the paper is in which file and how to build. |
| [`designs/`](designs/) | The designs of the paper as text and JSON files, and `check_designs.py`, which checks all of them with exact integers. |
| [`programs/`](programs/) | The search and checking programs that the paper names. `programs/README.md` has one line for each. |
| [`olh-search/`](olh-search/), [`runs/`](runs/) | The exhaustive search for 11 and 12 runs (Rust) and its logs: no design with 9 columns, so k\*(11) = k\*(12) = 8. Not formally verified and not among the results of the paper, which proves 8 ≤ k\* ≤ 9 for both; see `programs/exhaustive/README.md`. |
| `OLH.lean`, `designs.txt`, `check.py`, `ext2.c`, `parallel-task.md` | The first designs with 8 columns and the brief for the exhaustive search, kept as they were. The current definitions are in `lean/OLH.lean`. |

## How to check

```sh
python3 designs/check_designs.py      # every design file, exact integers, a few seconds
cd lean && ./build.sh                 # the Lean files except the 256-run design, about 30 minutes
cd lean && ./build.sh all             # everything; the 256-run design adds about an hour and a half
cd lean/mathlib && ./run.sh           # the files that use Mathlib (downloads Mathlib, about 6 GB)
cd lean/mathlib && ./run_256.sh       # the distances of the 256-run design; after the two lines above
cd lean/mathlib && ./run_examples.sh  # the designs are designs of Propositions 1 and 2; after build.sh and run.sh
```

Lean 4.36.0. No file contains `sorry` or `native_decide`. Every theorem depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`); `lean/lean_output/` and
`lean/mathlib/Check_*.txt` have the printed lists.

## Main results and where they are checked

| Result | Lean theorem | File |
|---|---|---|
| Theorem 1 (a): k\*(n) ≤ n − 2 when 4 divides n | `no_saturated_of_four_dvd` | `lean/OLH_upper.lean` |
| Theorem 1 (a): n − 2 columns only if x² + y² = 3(n² − 1)z² has a solution. By the proof of the paper, through Proposition 5 | `law_of_four_dvd_hasse`, `no_olh_of_prime_odd_power` | `lean/mathlib/OLH_theorem1a.lean`, `lean/mathlib/OLH_corollary1.lean` |
| The same statement by an elementary proof in core Lean (Lagrange's four-square theorem and quaternions; written out in `programs/removed_from_paper.md`) | `two_squares_of_four_dvd` | `lean/OLH_law_cases.lean` |
| Proposition 5 (Appendix B): the conditions from rational quadratic forms (Hilbert symbols, Hasse invariant) | `theorem2` | `lean/mathlib/OLH_theorem2.lean` |
| Theorem 1 (b): n − 1 columns only for odd squares prime to 3; k\*(n) ≤ n − 3 for n ≡ 5 (mod 8) and n ≡ 19 (mod 24); k\*(n) ≤ n − 4 for n ≡ 7 (mod 8) and n ≡ 13, 17, 21 (mod 24) | `saturated_only_odd_square`, `no_olh_five_mod_eight`, `no_olh_nineteen`, `no_olh_seven_mod_eight`, `no_olh_plus` | `lean/mathlib/OLH_corollary2.lean` |
| The upper bounds of Table 2 for the odd run sizes 5 to 61; k\*(5) = 2, k\*(7) = 3, k\*(29) = 26 | `table1_odd_bound`, `kstar_5`, `kstar_7`, `kstar_29` | `lean/mathlib/OLH_corollary2.lean` |
| Theorem 2 (a): k\*(16) = 14, k\*(28) = 26 | `kstar_16`, `kstar_28` | `lean/OLH_many.lean` |
| Theorem 2 (a): k\*(40) = 38 | `kstar_40` | `lean/OLH40.lean` |
| k\*(256) = 254 | `kstar_256` | `lean/r256/R256.lean` |
| k\*(65536) = 65534 | `kstar_65536` | `lean/Rule65536.lean` |
| Theorem 3 (a): k\*(n) = n − 2 for every n = 2^m with m ≥ 4 a power of 2 | `kstar_rule_all` | `lean/mathlib/OLH_primitive.lean` |
| Theorem 2 (b): n − 4 columns for 52 and 56 runs; the same construction gives n − 4 columns for 32 and 40 runs (`designs/designs_fc.json`) | `exists_olh_52_48`, `exists_olh_56_52`, `exists_olh_32_28`, `exists_olh_40_36` | `lean/OLH_fc.lean` |
| Propositions 1 and 2: the constructions from two and from four circulant blocks, as general theorems; every design of the paper from these constructions is an instance | `prop2`, `prop5`, `m16_eq_tcb`, `fc32_eq_gs`, … | `lean/mathlib/OLH_circulant.lean`, `lean/mathlib/OLH_circulant4.lean`, `lean/mathlib/OLH_prop2_examples.lean`, `lean/mathlib/OLH_prop2_40.lean`, `lean/mathlib/OLH_prop5_examples.lean` |
| Lemma 2 (Appendix C): the product, and with it 14 columns for every multiple of 16 and 26 columns for every multiple of 28 | `prod_isOLH`, `exists_olh_mul_16`, `exists_olh_mul_28` | `lean/OLH_product.lean`, `lean/mathlib/OLH_multiples.lean` |
| Lemma 3 (Appendix C): k\*(q³) ≥ ⌊q/3⌋ for every prime q | `exists_cube` | `lean/OLH_cube.lean` |
| Lemma 4 (Appendix C): an orthogonal array of strength two with s² rows gives an orthogonal Latin hypercube with s² runs | `oa_isOLH` | `lean/OLH_oa.lean` |
| Theorem 4 (b): k\*(4q²) ≥ q for every prime power q ≡ 3 (mod 4) with q ≥ 11, by a lift from m to 4m runs and the Paley tournament | `exists_olh_four_primePow`, `h4lift_isOLH`, `psi_sq`, `paley_isDRT` | `lean/mathlib/OLH_rate.lean`, `lean/OLH_h4.lean`, `lean/mathlib/OLH_tournament.lean`, `lean/mathlib/OLH_paley.lean` |
| Theorem 4 (c): k orthogonal columns for every multiple of 4 from 1296k³ on, with no hypothesis; the columns of signs come from Paley and Sylvester matrices | `growth_four_rate`, `growth_four_cubic`, `exists_signs` | `lean/mathlib/OLH_rate.lean`, `lean/mathlib/OLH_signs.lean` |
| Theorem 4 (a): k orthogonal columns for every large n that is not 2 modulo 4 | `growth_all_unconditional` | `lean/mathlib/OLH_corollary4.lean` |
| 11 and 12 runs: a design with 8 columns exists and none has more than 9 | `kstar_11_bounds`, `kstar_12_bounds` | `lean/mathlib/OLH_small.lean` |
| The statements that use the theorem on sums of two squares (from Mathlib): the criterion in Theorem 1 (a), the remark on n = 12m + 4, and the border equation of Section 4.1 | `law_iff_even`, `sq_add_sq_of_four_dvd`, `law_iff_twelve`, `border_iff_law` | `lean/mathlib/OLH_two_squares.lean` |
| Theorem 4 (a) for odd n: k orthogonal columns for every large odd n | `growth_odd_unconditional` | `lean/mathlib/OLH_dirichlet.lean` |
| Theorem 5: two runs are at squared distance at most 2kS/n. The paper proves it with Jung's theorem; the Lean proof is a direct computation (written out in `programs/removed_from_paper.md`) | `maximin_bound`, `two_distances_olh` | `lean/mathlib/OLH_maximin.lean` |
| Theorem 5 and Corollary 1, the converse: a design attains the bound only if its runs split into n − k classes of equal size on which every column sums to zero; so no design with 52 runs and 48 columns attains it | `attains_converse`, `below_bound_of_parity`, `below_bound_52_48` | `lean/mathlib/OLH_maximin_converse.lean` |
| Every design of the rule of Theorem 3 (a) attains the bound: for every k ≥ 2 there is a design with n = 2^(2^k) runs and n − 2 columns whose runs are at squared distance 2S or 2S(n − 2)/n | `rule_attains_all`, `rule_two_distances` | `lean/mathlib/OLH_rule_distance.lean` |
| Every design of Theorem 3 (b) attains the bound: for every k ≥ 2 and t ≥ 0 there is a design with n = 2^(2^k + t) runs and n − 2^(t+1) columns whose runs split into 2^(t+1) classes, at squared distance 2S within a class and 2S(n − 2^(t+1))/n between classes | `pow_two_attains_all`, `rule_plus_two_distances`, `design_class_distances` | `lean/mathlib/OLH_pow2_distance.lean` |
| Squares, Section 4.3 (the coupling of Lin, Mukerjee and Tang 2009 with a general base): an orthogonal array of strength two with s² rows, k columns and s symbols, and an orthogonal Latin hypercube with s runs and p columns, give s² runs and p · 2⌊k/2⌋ columns; for a prime power s, p(s + 1) columns for odd s. With the designs of the repository as base: 121 runs and 96 columns, 289 and 216, 361 and 280, 529 and 432, 625 and 468, 729 and 616, 841 and 780 | `couple_isOLH`, `exists_couple_primePow`, `exists_olh_121_96`, …, `exists_olh_841_780` | `lean/mathlib/OLH_couple.lean`, `lean/mathlib/OLH_couple_examples.lean` |
| Eight designs attain this bound | `dist_16`, `dist_28`, `dist_40`, `dist_32_28`, `dist_40_36`, `dist_56_52`, `dist_64_60`, `dist_256_254` | `lean/OLH_dist.lean`, `lean/OLH_dist40.lean`, `lean/dist/OLH_dist4.lean`, `lean/mathlib/OLH_dist256.lean` |

### Powers of two: the doubling step (Proposition 4, Theorem 3 (b) and (c))

The rule of Theorem 3 (a) gives n − 2 columns for n = 2^m runs when m is a power of 2. The doubling step
of Proposition 4, which doubles the numbers of runs and of columns, extends it to every m ≥ 4.

| Statement | Lean theorem | File |
|---|---|---|
| Proposition 4: if X, Y are orthogonal Latin hypercubes with n runs and S, T sign matrices with orthogonal columns such that S splits X, T splits Y and XᵀT = SᵀY, then (X + nS, Y − nT; X − nS, −Y − nT) is an orthogonal Latin hypercube with 2n runs, and the hypotheses hold again; from two runs this gives 2^(t+1) runs and 2^t columns | `adjF_step`, `doubling`, `half_columns_doubling` | `lean/Doubling.lean` |
| Theorem 3 (b): for every k ≥ 2 and every t ≥ 0 there is an orthogonal Latin hypercube with n = 2^(2^k + t) runs and n − 2^(t+1) columns | `rule_plus_all` | `lean/mathlib/OLH_pow2.lean` (with `lean/RulePlus.lean`) |
| The rule satisfies the hypotheses of Proposition 4; Theorem 3 (b) through Proposition 4, from the field data `PrimData k` | `adjF_of_adj`, `rule_adj_prim`, `rule_doubling` | `lean/DoublingRule.lean` |
| Theorem 3 (b) with the doubling step in the form of contrasts, from the field data `PrimData k`, in core Lean; 32 runs and 28 columns, 64 and 56, 128 and 112, 512 and 508, 1024 and 1016, 131072 and 131068 | `rule_plus`, `exists_olh_rule_32_28`, … | `lean/RulePlus.lean`, `lean/RulePlusSmall.lean` |
| Theorem 3 (b), last statement: for every m ≥ 4 there is a design with n = 2^m runs and n − c columns with c² ≤ 2n | `pow_two_all` | `lean/mathlib/OLH_pow2.lean` |
| Theorem 3 (c): 3(4^m − 1) is a sum of two squares exactly when m is a power of 2; so for m ≥ 2 a design with 2^m runs and 2^m − 2 columns exists exactly when m is a power of 2 | `pow_two_law`, `olh_pow_two_iff` | `lean/mathlib/OLH_pow2.lean` |
| Theorem 3 (c): for n = 2^(2^k + 1), k ≥ 2 (32, 512, 131072, … runs): a design with n − 4 columns exists and none with n − 2, so k\*(n) is n − 4 or n − 3 | `pow_two_plus_one` | `lean/mathlib/OLH_pow2.lean` |
| The step in the form of contrasts applied to one factor: 2^(t+1) runs and 2^t columns, the number of columns of Sun, Liu and Lin (2009) | `half_columns` | `lean/RulePlus.lean` |

`programs/rule/rule_plus.py` builds these designs definition by definition as `lean/RulePlus.lean` does, and
`designs/olh32_28_rule.txt`, `olh128_112_rule.txt` and `olh512_508_rule.txt` are three of them.
`programs/rule/doubling_rule.py` builds the matrices X, Y, S and T of the proof of Theorem 3 (b) in the
notation of the paper and checks the hypotheses of Proposition 4 at every step, from 16 and from 256 runs.

Not in Lean: the density statement in the remarks on Theorem 1 (Landau's theorem), two remarks of
Appendix B on what Proposition 5 cannot exclude, and three computational remarks that no proof uses (the
search over borders of six rows, the projections and second-order correlations of the design with 256
runs, and the numerical check of Appendix B). The full list is in `lean/README.md`.

The numbers are those of the paper as of 29 November 2026 (five theorems, five propositions, and four
lemmas in Appendix C). Comments and file names in
`lean/` still carry the numbers of earlier drafts; `lean/README.md` has the map from the old numbers to
the new ones, and `programs/removed_from_paper.md` has the text that was cut from the paper, with the
Lean theorems that still prove it. The exhaustive searches for 11 and 12
runs are computations outside the paper (`programs/exhaustive/README.md`).

The p-adic Hilbert symbol behind Proposition 5 and Theorem 1 (b) comes from five files of the ATLAS project of Meta
(`lean/mathlib/MathlibExt/`, Apache 2.0, see the README and LICENSE there).
