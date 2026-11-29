# Lean files

Lean 4.24.0. Everything outside `mathlib/` is core Lean only: no Mathlib, no lake. No file contains
`sorry` or `native_decide`; the explicit designs are checked by kernel evaluation (`decide +kernel`).
`OLH.lean` holds the definitions: a design is a list of rows of integers, and `IsOLH n k rows` says that
it has n rows of length k, that every column is a rearrangement of the levels −(n−1), −(n−3), …, n−1,
and that every two different columns have inner product 0.

## Building

```sh
./build.sh          # everything except r256/, about 45 minutes on one core
./build.sh all      # also the 256-run design: 335 files, about two more hours
./build.sh clean
```

`build.sh` compiles the files of `build_order.txt` one at a time with `lean -o` (some need up to 3.6 GB
of memory) and then runs the four files `Check_*.lean`, which print the statement and the axioms of every
theorem named below, into `lean_output/`. With elan installed, `lean-toolchain` selects the Lean version.

`mathlib/run.sh` builds the two files that use Mathlib (tag v4.24.0) with lake. It downloads Mathlib and
its prebuilt cache, about 6 GB.

## Which statement of the paper is where

| Statement | Theorems | File |
|---|---|---|
| The design with 11 runs and 8 columns (Appendix B) | `exists_olh_11_8` | `OLH.lean` |
| No design with n − 1 columns when 4 divides n (Theorem 1) or 3 divides n (Corollary 2, part 1) | `no_saturated_of_four_dvd`, `no_saturated_of_three_dvd` | `OLH_upper.lean` |
| Theorem 1: if 4 divides n, a design with n − 2 columns gives an integer solution of x² + y² = 3(n² − 1)z² with z ≠ 0; Lagrange's four-square theorem | `two_squares_of_four_dvd`, `four_squares` | `OLH_law_cases.lean`, `FourSq.lean` |
| Corollary 1: no design with n − 2 columns for every multiple of 12 and for the 79 multiples of 4 up to 400 that fail the test | `no_olh_of_prime`, `no_olh_of_twelve_dvd`, `no_olh_8` … `no_olh_400` | `OLH_law_cases.lean` |
| The border equation of Section 3.1 | `border_shape`, `law_of_border` | `Border.lean` |
| Proposition 1 (stacking) for every c | `stack_pow`, `stack_pow_iter` | `OLH_stack.lean` |
| Theorem 3: k\*(16) = 14, k\*(28) = 26; the other designs from two circulant blocks and the cyclic designs | `kstar_16`, `kstar_28`, `olh_15_10` … `olh_53_11` | `OLH_many.lean` |
| Theorem 3: k\*(40) = 38; three more designs with 40 runs | `kstar_40`, `olh_40_38`, `olh_40_38_b`, `_c`, `_d` | `OLH40.lean`, `OLH40_b.lean`, `OLH40_c.lean`, `OLH40_d.lean` |
| Distances between runs, 16, 28 and 40 runs (Section 4.2) | `dist_16`, `dist_28`, `dist_40` | `OLH_dist.lean`, `OLH_dist40.lean` |
| Second-order correlations, 16, 28 and 40 runs (Section 4.2) | `alias_16_le`, `alias_16_ge`, `alias_28_le`, `alias_28_ge`, `alias_40_le`, `alias_40_ge` | `OLH_alias.lean`, `OLH_alias40b.lean` (parts in `OLH_alias40*.lean`) |
| Proposition 3 (product), for a given matrix of signs | `prod_isOLH` | `OLH_product.lean` |
| Six products checked directly | `olh_48_18`, `olh_56_26`, `olh_72_18`, `olh_84_26`, `olh_140_26`, `olh_196_16` | `Prod48.lean` … `Prod196.lean` |
| Theorem 4 and the further designs from four circulant blocks (Appendix A) | `exists_olh_17_12` … `exists_olh_61_52`, `exists_olh_sub_four`, `exists_olh_sub_eight` | `OLH_fc.lean`, with one design per `fc/FC<n>*.lean` |
| The nine further designs for 31 to 59 runs (Appendix A) | `exists_olh_31_24` … `exists_olh_59_48`, `exists_olh_sub_seven` | `OLH_fc2.lean`, with one design per `fc/FC<n>*.lean` |
| Corollary 3: the bounds for 32, 52 and 56 runs | Theorem 4 with `no_olh_32`, `no_olh_56`, `no_saturated_of_four_dvd` | as above |
| Lemma 2; cubes of primes; Theorems 5 and 6 from their classical inputs | `oa_isOLH`, `exists_cube`, `growth_odd`, `growth_four_of_arrays`, `growth_all` | `OLH_oa.lean`, `OLH_cube.lean`, `OLH_growth.lean` |
| Theorem 5 with no hypothesis (Dirichlet's theorem from Mathlib) | `growth_odd_unconditional` | `mathlib/OLH_dirichlet.lean` |
| Theorem 7 for 16 runs, entry by entry | `olh_16_14` | `r16/R16.lean` |
| The design with 64 runs and 60 columns, entry by entry | `olh_64_60` | `r64/R64.lean` |
| Theorem 7 for 256 runs, entry by entry; k\*(256) = 254 | `olh_256_254`, `kstar_256` | `r256/R256.lean` |
| Theorem 7 for every m, given the field data `PrimData k` | `ruleDesign_isOLH`, `rule_general` | `RuleMain.lean` (with `RuleSum.lean`, `RuleWeights.lean`, `RuleLatin.lean`) |
| Theorem 7 for 16, 256 and 65536 runs from the general proof; k\*(65536) = 65534 | `exists_olh_rule_16`, `exists_olh_rule_256`, `exists_olh_rule_65536`, `kstar_65536` | `Rule16.lean`, `Rule256.lean`, `Rule65536.lean` (with `RuleRegister.lean`, `Rule65536_reg.lean`) |
| Theorem 7 for every m = 2^k, k ≥ 2, with no hypothesis (finite fields from Mathlib) | `rule_all`, `kstar_rule_all` | `mathlib/OLH_primitive.lean` (with `RulePrim.lean`) |
| Lemma 3: the computation for 16, 28, 40, 52 and 88 runs | `lattice_16` … `lattice_88` | `OLH_lattice.lean` |

Not in Lean: Theorem 2 and Corollary 2 beyond the multiples of 3 and 4, Proposition 4 as a general
statement, Lemma 1 in general, the classical theorems behind Theorem 6, and the exhaustive searches for
11 and 12 runs. Appendix D of the paper says what has to be trusted for each statement.

## Notes

* Three names are defined twice: `m40` (`OLH40.lean`, `OLH_many.lean`), `olh_16_14` (`OLH_many.lean`,
  `r16/R16.lean`) and `prime_dvd_mul` (`FourSq.lean`, `OLH_cube.lean`). No file imports both members of
  a pair, and this is why there are four `Check_*.lean` files and not one.
* The comments inside some Lean files give theorem and section numbers of earlier drafts of the paper.
  The table above is the current map.
* The files of `fc/`, `r16/`, `r64/` and `r256/` are written by the generators in `../programs`
  (`gen_fc_lean.py`, `gen_rule_lean.py`): the design, then its columns in groups, then the statement.

## What was compiled where

* All files outside `mathlib/`: compiled with Lean 4.24.0 on Linux x86-64 between 26 and 28 November 2026,
  in the working folders these files were copied from.
* `mathlib/OLH_dirichlet.lean`: compiled with lake and Mathlib v4.24.0 on macOS (27 November 2026).
* `mathlib/OLH_primitive.lean`: compiled with plain `lean` against Mathlib v4.24.0 built from source
  (commit f897ebcf). Not yet built through `mathlib/run.sh` with the prebuilt Mathlib cache.
