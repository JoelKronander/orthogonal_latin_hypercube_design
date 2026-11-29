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
python3 designs/check_designs.py      # every design file, exact integers, about a second
cd lean && ./build.sh                 # the Lean files except the 256-run design, about 30 minutes
cd lean && ./build.sh all             # everything; the 256-run design adds about an hour and a half
cd lean/mathlib && ./run.sh           # the files that use Mathlib (downloads Mathlib, about 6 GB)
cd lean/mathlib && ./run_256.sh       # the distances of the 256-run design; after the two lines above
cd lean/mathlib && ./run_examples.sh  # the designs are designs of Propositions 2 and 5; after build.sh and run.sh
```

Lean 4.36.0. No file contains `sorry` or `native_decide`. Every theorem depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`); `lean/lean_output/` and
`lean/mathlib/Check_*.txt` have the printed lists.

## Main results and where they are checked

| Result | Lean theorem | File |
|---|---|---|
| k\*(n) ≤ n − 2 when 4 divides n | `no_saturated_of_four_dvd` | `lean/OLH_upper.lean` |
| n − 2 columns only if x² + y² = 3(n² − 1)z² has a solution | `two_squares_of_four_dvd` | `lean/OLH_law_cases.lean` |
| Theorem 2: the bound from rational quadratic forms (Hilbert symbols, Hasse invariant) | `theorem2` | `lean/mathlib/OLH_theorem2.lean` |
| Corollary 2: n − 1 columns only for odd squares prime to 3; k\*(n) ≤ n − 3 for n ≡ 5 (mod 8) and n ≡ 19 (mod 24); k\*(n) ≤ n − 4 for n ≡ 7 (mod 8) and n ≡ 13, 17, 21 (mod 24) | `saturated_only_odd_square`, `no_olh_five_mod_eight`, `no_olh_nineteen`, `no_olh_seven_mod_eight`, `no_olh_plus` | `lean/mathlib/OLH_corollary2.lean` |
| The upper bounds of Table 1 for the odd run sizes 5 to 61; k\*(5) = 2, k\*(7) = 3, k\*(29) = 26 | `table1_odd_bound`, `kstar_5`, `kstar_7`, `kstar_29` | `lean/mathlib/OLH_corollary2.lean` |
| k\*(16) = 14, k\*(28) = 26 | `kstar_16`, `kstar_28` | `lean/OLH_many.lean` |
| k\*(40) = 38 | `kstar_40` | `lean/OLH40.lean` |
| k\*(256) = 254 | `kstar_256` | `lean/r256/R256.lean` |
| k\*(65536) = 65534 | `kstar_65536` | `lean/Rule65536.lean` |
| k\*(n) = n − 2 for every n = 2^m with m ≥ 4 a power of 2 | `kstar_rule_all` | `lean/mathlib/OLH_primitive.lean` |
| n − 4 columns for 32, 40, 52 and 56 runs | `exists_olh_32_28`, … | `lean/OLH_fc.lean` |
| Propositions 2 and 5: the constructions from two and from four circulant blocks, as general theorems; every design of the paper from these constructions is an instance | `prop2`, `prop5`, `m16_eq_tcb`, `fc32_eq_gs`, … | `lean/mathlib/OLH_circulant.lean`, `lean/mathlib/OLH_circulant4.lean`, `lean/mathlib/OLH_prop2_examples.lean`, `lean/mathlib/OLH_prop2_40.lean`, `lean/mathlib/OLH_prop5_examples.lean` |
| Lemma 1, as a general theorem: for a prime power q and d ≥ 1, an OLH(q, p) gives an OLH(q^d, ⌊N/d⌋·p) with N = (q^d − 1)/(q − 1) | `lemma1` | `lean/mathlib/OLH_lemma1.lean`, `lean/mathlib/OLH_lemma1_array.lean` |
| Lemma 3, as a general theorem: the differences of the autocorrelation vectors generate all integer vectors with entries divisible by 4 and sum zero | `lemma3` | `lean/mathlib/OLH_lemma3.lean` |
| Theorem 7 (a): k\*(4q²) ≥ q for every prime power q ≡ 3 (mod 4) with q ≥ 11, by a lift from m to 4m runs and the Paley tournament | `exists_olh_four_primePow`, `h4lift_isOLH`, `psi_sq`, `paley_isDRT` | `lean/mathlib/OLH_rate.lean`, `lean/OLH_h4.lean`, `lean/mathlib/OLH_tournament.lean`, `lean/mathlib/OLH_paley.lean` |
| Theorem 7 (b): k orthogonal columns for every multiple of 4 from 1296k³ on, with no hypothesis; the columns of signs come from Paley and Sylvester matrices | `growth_four_rate`, `growth_four_cubic`, `exists_signs` | `lean/mathlib/OLH_rate.lean`, `lean/mathlib/OLH_signs.lean` |
| Corollary 4: k orthogonal columns for every large n that is not 2 modulo 4 | `growth_all_unconditional` | `lean/mathlib/OLH_corollary4.lean` |
| 11 and 12 runs: a design with 8 columns exists and none has more than 9 | `kstar_11_bounds`, `kstar_12_bounds` | `lean/mathlib/OLH_small.lean` |
| The statements that use the theorem on sums of two squares (from Mathlib): the remark after Theorem 1, Corollary 1 part 3, Corollary 2 part 4, and the border equation of Section 4.2 | `law_iff_even`, `sq_add_sq_of_four_dvd`, `law_iff_twelve`, `border_iff_law` | `lean/mathlib/OLH_two_squares.lean` |
| k orthogonal columns for every large odd n | `growth_odd_unconditional` | `lean/mathlib/OLH_dirichlet.lean` |
| Two runs are at squared distance at most 2kS/n (Proposition 6) | `maximin_bound`, `two_distances_olh` | `lean/mathlib/OLH_maximin.lean` |
| The converse: a design attains the bound only if its runs split into n − k classes of equal size on which every column sums to zero; so no design with 52 runs and 48 columns attains it | `attains_converse`, `below_bound_of_parity`, `below_bound_52_48` | `lean/mathlib/OLH_maximin_converse.lean` |
| Every design of the rule of Theorem 4 attains the bound: for every k ≥ 2 there is a design with n = 2^(2^k) runs and n − 2 columns whose runs are at squared distance 2S or 2S(n − 2)/n | `rule_attains_all`, `rule_two_distances` | `lean/mathlib/OLH_rule_distance.lean` |
| Eight designs attain this bound | `dist_16`, `dist_28`, `dist_40`, `dist_32_28`, `dist_40_36`, `dist_56_52`, `dist_64_60`, `dist_256_254` | `lean/OLH_dist.lean`, `lean/OLH_dist40.lean`, `lean/dist/OLH_dist4.lean`, `lean/mathlib/OLH_dist256.lean` |

Not in Lean: the density statement of Corollary 1
(Landau's theorem), the two remarks on Theorem 2 that use the Hasse–Minkowski theorem, and the
heuristics of Section 5. The full list is in `lean/README.md`. The exhaustive searches for 11 and 12
runs are computations outside the paper (`programs/exhaustive/README.md`).

The p-adic Hilbert symbol behind Theorem 2 comes from five files of the ATLAS project of Meta
(`lean/mathlib/MathlibExt/`, Apache 2.0, see the README and LICENSE there).
