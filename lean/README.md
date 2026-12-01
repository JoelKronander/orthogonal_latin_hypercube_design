# Lean files

Lean 4.36.0. Everything outside `mathlib/` is core Lean only: no Mathlib, no lake. No file contains
`sorry` or `native_decide`; the explicit designs are checked by kernel evaluation (`decide +kernel`).
`OLH.lean` holds the definitions: a design is a list of rows of integers, and `IsOLH n k rows` says that
it has n rows of length k, that every column is a rearrangement of the levels −(n−1), −(n−3), …, n−1,
and that every two different columns have inner product 0.

## Building

```sh
./build.sh          # everything except r256/, about 30 minutes on one core
./build.sh all      # also the 256-run design: 336 files, about an hour and a half more
./build.sh clean
```

`build.sh` compiles the files of `build_order.txt` one at a time with `lean -o` (some need up to 3.6 GB
of memory) and then runs the five files `Check_*.lean`, which print the statement and the axioms of every
theorem named below. Their output is in `lean_output/`; after a build, `git diff lean_output` shows
whether yours is the same. With elan installed, `lean-toolchain` selects the Lean version.

`mathlib/run.sh` builds the files that use Mathlib (tag v4.36.0) with lake: `OLH_dirichlet.lean`,
`OLH_primitive.lean`, `OLH_maximin.lean`, the eight files behind Proposition 5 and Theorem 1
(`OLH_symbol.lean`, `OLH_witt.lean`, `OLH_hasse_main.lean`, `OLH_hilbert.lean`, `OLH_theorem2.lean`,
`OLH_corollary2.lean`, `OLH_corollary1.lean`, `OLH_theorem1a.lean`), which use five files of the ATLAS project for the p-adic Hilbert symbol
(`mathlib/MathlibExt/`, with its own README and licence), `OLH_circulant.lean` and
`OLH_circulant4.lean` (Propositions 1 and 2), `OLH_tournament.lean`, `OLH_paley.lean`,
`OLH_signs.lean` and `OLH_rate.lean` (Theorem 4 (b) and (c)), `OLH_corollary4.lean` (Theorem 4 (a)),
`OLH_multiples.lean` (Lemma 2 for the multiples of 16 and of 28),
`OLH_maximin_converse.lean` (the converse in Theorem 5, and Corollary 1), `OLH_rule_distance.lean` (the
designs of Theorem 3 (a) attain the distance bound) and
`OLH_two_squares.lean` (the statements that use the theorem on sums of two squares), `OLH_small.lean`
(the bounds for 11 and 12 runs) and `OLH_pow2.lean` (Theorem 3 (b) and (c)) and `OLH_pow2_distance.lean` (the designs of Theorem 3 (b) attain the distance bound), `OLH_couple.lean` and `OLH_couple_examples.lean` (the coupling for squares). It downloads Mathlib
and its prebuilt cache, about 6 GB, and writes the statements and axioms to `mathlib/Check_theorem2.txt`,
`mathlib/Check_circulant.txt`, `mathlib/Check_rate.txt`,
`mathlib/Check_distance.txt`, `mathlib/Check_two_squares.txt`, `mathlib/Check_small.txt`, `mathlib/Check_pow2.txt` and `mathlib/Check_pow2_distance.txt`. `mathlib/run_examples.sh` then checks that the designs of the paper are
designs of Propositions 1 and 2, compiles `OLH_couple_examples.lean` and writes `mathlib/Check_couple.txt`; it needs the compiled files of this folder and of `fc/` (`./build.sh`). `mathlib/run_256.sh` then compiles `OLH_dist256.lean`, which also needs the
compiled files of `r256/` (`./build.sh all`). `mathlib/build_output.txt` has what the other files printed
when we compiled them.

## Which statement of the paper is where

| Statement | Theorems | File |
|---|---|---|
| The design with 11 runs and 8 columns (Appendix A) | `exists_olh_11_8` | `OLH.lean` |
| 8 ≤ k\*(11) ≤ 9 and 8 ≤ k\*(12) ≤ 9: a design with 8 columns exists (`exists_olh_11_8`, `exists_olh_12_8`), and no design has more than 9 columns (`table1_odd_bound` for 11 runs, `no_olh_12` for 12) | `kstar_11_bounds`, `kstar_12_bounds` | `mathlib/OLH_small.lean` |
| No design with n − 1 columns when 4 divides n or 3 divides n (part of Theorem 1), in core Lean | `no_saturated_of_four_dvd`, `no_saturated_of_three_dvd` | `OLH_upper.lean` |
| The Hasse invariant and the discriminant do not depend on the orthogonal basis (Serre, Chapter IV, Theorem 5), for any symbol with the five properties of the Hilbert symbol | `IsSymbol.binary`, `hasse_perm`, `exchange`, `complete` | `mathlib/OLH_symbol.lean`, `mathlib/OLH_witt.lean` |
| The Hilbert symbol (a, b)_p with the definition of the paper, its five properties, and the local rules of Appendix B | `hilb_eq_one_iff`, `hilb_isSymbol`, `hilb_odd_units`, `hilb_odd_unit_prime`, `hilb_two_units`, `hilb_two_unit_two`, `isSquare_two_of_mod_eight`, `isSquare_odd_of_sq_mod` | `mathlib/OLH_hilbert.lean` (with `mathlib/MathlibExt/`) |
| Proposition 5, parts 1 to 3; a design with n runs has at most n − 1 columns | `theorem2_abstract`, `theorem2`, `cols_lt_runs` | `mathlib/OLH_hasse_main.lean`, `mathlib/OLH_theorem2.lean` |
| Theorem 1 (b), first statement: n − 1 columns only for an odd perfect square not divisible by 3; no two orthogonal columns for n ≡ 2 (mod 4) | `saturated_only_odd_square`, `le_one_of_two_mod_four` | `mathlib/OLH_corollary2.lean` |
| Theorem 1 (b), the classes modulo 8 and modulo 24, and all of it as one bound for odd n | `no_olh_five_mod_eight`, `no_olh_seven_mod_eight`, `no_olh_plus`, `no_olh_nineteen`, `cor2_bound` | `mathlib/OLH_corollary2.lean` |
| Table 2, the upper bounds for the odd run sizes 5 to 61, with the three run sizes where Proposition 5 gives one less than Theorem 1 (b) | `table1_odd_bound`, `no_olh_33_31`, `no_olh_35_33`, `no_olh_51_49` | `mathlib/OLH_corollary2.lean` |
| k\*(5) = 2, k\*(7) = 3, and k\*(29) = 26 (Theorem 2 (a)) | `kstar_5`, `kstar_7`, `kstar_29` | `mathlib/OLH_corollary2.lean` |
| Theorem 1 (a), last statement: no design with n − 2 columns when a prime p ≡ 3 (mod 4) divides 3(n² − 1) to an odd power, and none for n ≡ 0 or 8 modulo 12; through Proposition 5 | `no_olh_of_prime_odd_power`, `no_olh_zero_or_eight_mod_twelve` | `mathlib/OLH_corollary1.lean` |
| Theorem 1 (a) by the proof of the paper, through Proposition 5: if 4 divides n, a design with n − 2 columns gives an integer solution of x² + y² = 3(n² − 1)z² with z ≠ 0, because every prime q ≡ 3 (mod 4) divides 3(n² − 1) to an even power | `law_of_four_dvd_hasse`, `sq_add_sq_of_four_dvd_hasse`, `even_multiplicity_of_olh` | `mathlib/OLH_theorem1a.lean` |
| The same statement by the elementary proof, in core Lean, with Lagrange's four-square theorem and quaternions in place of the Hilbert symbol (the proof is written out in `../programs/removed_from_paper.md`) | `two_squares_of_four_dvd`, `four_squares` | `OLH_law_cases.lean`, `FourSq.lean` |
| The remarks on Theorem 1: no design with n − 2 columns for every multiple of 12 and for the 79 multiples of 4 up to 400 that fail the test, from the elementary proof | `no_olh_of_prime`, `no_olh_of_twelve_dvd`, `no_olh_8` … `no_olh_400` | `OLH_law_cases.lean` |
| The border equation of Section 4.1 | `border_shape`, `law_of_border` | `Border.lean` |
| The statements that use the theorem on sums of two squares (`Nat.eq_sq_add_sq_iff` of Mathlib). The equation x² + y² = Nz² has a solution with z ≠ 0 exactly when every prime q ≡ 3 (mod 4) divides N to an even power, and exactly when N is a sum of two squares (the criterion in Theorem 1 (a)). If 4 divides n and a design with n − 2 columns exists, 3(n² − 1) is a sum of two squares. For n = 12m + 4 the equation of Theorem 1 is solvable exactly when 4m + 1 and 12m + 5 are sums of two squares (the remarks on Theorem 1). The border equation has a solution exactly when the equation of Theorem 1 has one | `law_iff_even`, `law_iff_sq_add_sq`, `sq_add_sq_of_four_dvd`, `no_olh_of_not_sq_add_sq`, `law_iff_twelve`, `border_of_law`, `border_iff_law` | `mathlib/OLH_two_squares.lean` |
| Proposition 1 as a general theorem: the design `tcb q f a b V W` from two circulant blocks with a border | `prop2` | `mathlib/OLH_circulant.lean` |
| The designs of Theorem 2 (a) and the eight further designs from two circulant blocks are designs of Proposition 1: each equals `tcb …` for its sequences, and conditions (i) to (iii) hold | `m15_eq_tcb`, `m15_prop2` … `m29_eq_tcb`, `m29_prop2`; `m40_eq_tcb`, `m40_prop2`, and the same for `m40b`, `m40c`, `m40d` | `mathlib/OLH_prop2_examples.lean`, `mathlib/OLH_prop2_40.lean` |
| Proposition 2 as a general theorem: the design `gs q f z a b c d k0 k1 k2 k3` from four circulant blocks in the Goethals–Seidel array, with a border and `z` rows of zeros | `prop5` | `mathlib/OLH_circulant4.lean` |
| The 29 designs from four circulant blocks are designs of Proposition 2 | `fc17_eq_gs`, `olh_17_12_prop5` … `fc61_eq_gs`, `olh_61_52_prop5` | `mathlib/OLH_prop5_examples.lean` |
| Lemma 1 (stacking) for every c | `stack_pow`, `stack_pow_iter` | `OLH_stack.lean` |
| Theorem 2 (a): k\*(16) = 14, k\*(28) = 26; the other designs from two circulant blocks and the cyclic designs | `kstar_16`, `kstar_28`, `olh_15_10` … `olh_53_11` | `OLH_many.lean` |
| Theorem 2 (a): k\*(40) = 38; three more designs with 40 runs | `kstar_40`, `olh_40_38`, `olh_40_38_b`, `_c`, `_d` | `OLH40.lean`, `OLH40_b.lean`, `OLH40_c.lean`, `OLH40_d.lean` |
| Theorem 5: two runs are at squared distance at most 2kS/n; the two distances of a design whose runs split into classes on which every column sums to zero | `maximin_bound`, `two_distances_olh` | `mathlib/OLH_maximin.lean` (with `OLH_groups.lean`) |
| The converse in Theorem 5, and Corollary 1: if no two runs are closer than 2kS/n, then "equal or at squared distance 2S" is an equivalence relation whose classes have n/(n − k) runs, and every column sums to zero on every class. For even n this needs 2(n − k) to divide n, so every design with 52 runs and 48 columns has two runs closer than the bound | `attains_converse`, `below_bound_of_parity`, `below_bound_sub_four`, `below_bound_52_48` | `mathlib/OLH_maximin_converse.lean` |
| Every design of the rule of Theorem 3 (a) attains the distance bound. Every column is a sum of contrasts χ(ε, w) with w ≠ 0, so it sums to zero over the runs with first bit 0 and over the runs with first bit 1; by Theorem 5, two runs with the same first bit are at squared distance 2S and two runs with different first bits at 2S(n − 2)/n. For every k ≥ 2 such a design exists with n = 2^(2^k) | `rule_two_distances`, `rule_attains`, `rule_attained`, `rule_attains_all`, `design_two_distances` | `mathlib/OLH_rule_distance.lean` |
| Every design of Theorem 3 (b) attains the distance bound. A step of `RulePlus.lean` puts one more bit in front of every functional, so after t steps every functional is `pre ++ w` with `pre` of length t + 1 and w ≠ 0; every column then sums to zero on each of the 2^(t+1) classes of runs with the same first t + 1 bits, and by Theorem 5 two runs of the same class are at squared distance 2S and two runs of different classes at 2kS/n. For every k ≥ 2 and t ≥ 0 | `sufSys_step`, `sufSys_iter`, `class_sum`, `design_class_distances`, `adj_two_distances`, `rule_plus_two_distances`, `pow_two_attains_all` | `mathlib/OLH_pow2_distance.lean` |
| Squares (Section 4.3): the coupling of Lin, Mukerjee and Tang (2009) with a general base design. `oa_isOLH` (Lemma 4) is the case of a single column. For a prime power q the array is `oaF` over the field with q elements | `couple_isOLH`, `exists_couple_primePow` | `mathlib/OLH_couple.lean` |
| Squares (Section 4.3): the coupling with the designs with 11, 17, 19, 23, 25, 27 and 29 runs as base | `exists_olh_121_96`, `exists_olh_289_216`, `exists_olh_361_280`, `exists_olh_529_432`, `exists_olh_625_468`, `exists_olh_729_616`, `exists_olh_841_780` | `mathlib/OLH_couple_examples.lean` |
| Distances between the runs, run by run: 16, 28 and 40 runs with n − 2 columns; 32, 40, 56 and 64 runs with n − 4 columns (Section 5) | `dist_16`, `dist_28`, `dist_40`, `dist_32_28`, `dist_40_36`, `dist_56_52`, `dist_64_60`, each with `_both` or `_min`, `_max` | `OLH_dist.lean`, `OLH_dist40.lean`, `dist/OLH_dist4.lean` (parts in `dist/`) |
| Distances between the runs of the design with 256 runs, from Theorem 5 and its two classes of runs | `rule256_groups`, `dist_256_254`, `dist_256_254_both` | `r256/R256_groups.lean`, `mathlib/OLH_dist256.lean` |
| Second-order correlations, 16, 28 and 40 runs (Section 4.1) | `alias_16_le`, `alias_16_ge`, `alias_28_le`, `alias_28_ge`, `alias_40_le`, `alias_40_ge` | `OLH_alias.lean`, `OLH_alias40b.lean` (parts in `OLH_alias40*.lean`) |
| Theorem 3 for 16 runs, entry by entry | `olh_16_14` | `r16/R16.lean` |
| The design with 64 runs and 60 columns, entry by entry | `olh_64_60` | `r64/R64.lean` |
| Theorem 3 for 256 runs, entry by entry; k\*(256) = 254 | `olh_256_254`, `kstar_256` | `r256/R256.lean` |
| Theorem 3 (a) for every m, given the field data `PrimData k` | `ruleDesign_isOLH`, `rule_general` | `RuleMain.lean` (with `RuleSum.lean`, `RuleWeights.lean`, `RuleLatin.lean`) |
| Theorem 3 (a) for 16, 256 and 65536 runs from the general proof; k\*(65536) = 65534 | `exists_olh_rule_16`, `exists_olh_rule_256`, `exists_olh_rule_65536`, `kstar_65536` | `Rule16.lean`, `Rule256.lean`, `Rule65536.lean` (with `RuleRegister.lean`, `Rule65536_reg.lean`) |
| Theorem 3 (a) for every m = 2^k, k ≥ 2, with no hypothesis (finite fields from Mathlib) | `rule_all`, `kstar_rule_all` | `mathlib/OLH_primitive.lean` (with `RulePrim.lean`) |
| Theorem 3 (b), the doubling step in the form of contrasts: one more factor. Two systems of marked columns are adjoint when the coefficient of the mark of c′ in c equals the coefficient of the mark of c in c′; from an adjoint pair for m factors, `stepG` gives one for m + 1 factors with twice as many columns. The rule and the rule with the second weight sequence reversed are an adjoint pair | `adj_step`, `adj_plus`, `rule_adj` | `RulePlus.lean` |
| Theorem 3 (b): 2^(2^k + t) runs and 2^(2^k + t) − 2^(t+1) columns, for every k ≥ 1 and t, given the field data `PrimData k`; 2^(t+1) runs and 2^t columns from one factor | `rule_plus`, `half_columns` | `RulePlus.lean` |
| Proposition 4 (doubling), for columns given as functions on the runs. If X, Y are orthogonal Latin hypercubes with n runs and S, T sign matrices with orthogonal columns such that S splits X, T splits Y and XᵀT = SᵀY, then (X + nS, Y − nT; X − nS, −Y − nT) is an orthogonal Latin hypercube with 2n runs and the hypotheses hold again; t steps; from two runs, 2^(t+1) runs and 2^t columns | `adjF_step`, `doubling`, `half_columns_doubling` | `Doubling.lean` |
| An adjoint pair of systems of contrasts satisfies the hypotheses of Proposition 4; Theorem 3 (b) through Proposition 4 | `adjF_of_adj`, `rule_adj_prim`, `rule_doubling` | `DoublingRule.lean` |
| Theorem 3 (b) for small sizes: 32 runs and 28 columns, 64 and 56, 128 and 112, 512 and 508, 1024 and 1016, 131072 and 131068, from the registers of `Rule16.lean`, `Rule256.lean` and `Rule65536.lean` | `exists_olh_rule_32_28`, `exists_olh_rule_64_56`, `exists_olh_rule_128_112`, `exists_olh_rule_512_508`, `exists_olh_rule_1024_1016`, `exists_olh_rule_131072` | `RulePlusSmall.lean` |
| Theorem 3 (b) for every k ≥ 2 and t with no hypothesis; for every m ≥ 4 a design with 2^m runs and 2^m − c columns, c² ≤ 2 · 2^m | `rule_plus_all`, `pow_two_all` | `mathlib/OLH_pow2.lean` |
| Theorem 3 (c): 3(4^m − 1) is a sum of two squares exactly when m is a power of 2 (m ≥ 1); for m ≥ 2 a design with 2^m runs and 2^m − 2 columns exists exactly when m is a power of 2; for n = 2^(2^k + 1), k ≥ 2, a design with n − 4 columns exists and none with n − 2 | `pow_two_law`, `no_olh_pow_two`, `olh_pow_two_iff`, `pow_two_plus_one` | `mathlib/OLH_pow2.lean` |
| Lemma 2 (product), for a given matrix of signs | `prod_isOLH` | `OLH_product.lean` |
| Lemma 2 with the designs of Theorem 2 and the Sylvester and Paley matrices of order 16 and 28: 14 columns for every multiple of 16, 26 columns for every multiple of 28 | `exists_olh_mul_16`, `exists_olh_mul_28` | `mathlib/OLH_multiples.lean` |
| Theorem 2 (b) (52 and 56 runs) and the further designs from four circulant blocks (`designs/designs_fc.json`), among them 32 runs with 28 columns and 40 with 36 | `exists_olh_17_12` … `exists_olh_61_52`, `exists_olh_sub_four`, `exists_olh_sub_eight` | `OLH_fc.lean`, with one design per `fc/FC<n>*.lean` |
| The nine further designs for 31 to 59 runs (`designs/designs_fc.json`) | `exists_olh_31_24` … `exists_olh_59_48`, `exists_olh_sub_seven` | `OLH_fc2.lean`, with one design per `fc/FC<n>*.lean` |
| Theorem 2 (b): the bounds for 52 and 56 runs; the same for 32 runs | the designs above with `no_olh_32`, `no_olh_56`, `no_saturated_of_four_dvd` | as above |
| Lemma 4; Lemma 3 (cubes of primes); Theorem 4 (a) for odd n from Dirichlet's theorem as a hypothesis; an earlier route to growth along the multiples of 4, from two classical theorems stated as hypotheses, which `mathlib/OLH_rate.lean` replaces | `oa_isOLH`, `exists_cube`, `growth_odd`, `growth_four_of_arrays`, `growth_all` | `OLH_oa.lean`, `OLH_cube.lean`, `OLH_growth.lean` |
| Theorem 4 (a) for odd n with no hypothesis (Dirichlet's theorem from Mathlib) | `growth_odd_unconditional` | `mathlib/OLH_dirichlet.lean` |
| The lift in the proof of Theorem 4: an OLH(m, k) and a matrix with 3m rows and k orthogonal columns whose blocks of three rows are signed permutations of (2, 1, 0) give an OLH(4m, k) | `h4lift_isOLH`, `exists_h4lift`, `tprod_isOLH` | `OLH_h4.lean` (it imports `OLH_dprod.lean`, the direct product of two designs, which the paper does not use) |
| Such a matrix with 3v² rows and v columns from a doubly regular tournament of order v ≥ 10 | `psi_sq`, `layer_dot`, `exists_olh_four_sq` | `mathlib/OLH_tournament.lean` |
| The Paley tournament of a field with q ≡ 3 (mod 4) elements is doubly regular; the array of Lemma 4 over a field | `paley_isDRT`, `jacobsthal`, `oaF_isOA`, `exists_olh_sq` | `mathlib/OLH_paley.lean` |
| Theorem 4 (b): an OLH(4q², q) for every prime power q ≡ 3 (mod 4) with q ≥ 11, with no hypothesis | `exists_olh_four_primePow` | `mathlib/OLH_rate.lean` |
| The columns of signs for Theorem 4 (c): for v = 3^j with j ≥ 3 odd and K = 2^c ≤ v, K mutually orthogonal columns of signs of length 4v². They are Paley matrices of order v + 1 stacked on Sylvester matrices of order K; no Hadamard matrix of order 4v² is used | `exists_signs`, `pal_signs`, `syl_signs`, `orthSigns_stack`, `orthSigns_rep`, `exists_split`, `exists_paley` | `mathlib/OLH_signs.lean` |
| Theorem 4 (c): k columns for every multiple of 4 from 1296k³ on, with no hypothesis | `growth_four_rate`, `growth_four_cubic` | `mathlib/OLH_rate.lean` |
| Theorem 4 (a): for every k, k columns for every large n that is not 2 modulo 4, with no hypothesis | `growth_all_unconditional` | `mathlib/OLH_corollary4.lean` |

Not in Lean: the density statement in the remarks on Theorem 1 (Landau's theorem), and two remarks
of Appendix B on what Proposition 5 cannot exclude (that it gives nothing for k ≤ n − 4, and
that for multiples of 4 it gives exactly the bound of Theorem 1 (a)). Three computational remarks of the
paper, which no proof uses, are not in Lean either: the search over borders of six rows (Appendix A,
`../programs/four_circulant/border6.py`, `enum6all.py`, `enum6v.py`), the projections and second-order
correlations of the design with 256 runs (Section 4.2, `../programs/rule/sanity256.py`), and the
numerical check of Appendix B (`../programs/upper_bounds/appC_check.py`). Appendix D of the paper says
what has to be trusted for each statement. The exhaustive searches for 11 and 12 runs, which find no design with 9
columns, are computations outside the paper: see `../programs/exhaustive/README.md`.

## Notes

* Three names are defined twice: `m40` (`OLH40.lean`, `OLH_many.lean`), `olh_16_14` (`OLH_many.lean`,
  `r16/R16.lean`) and `prime_dvd_mul` (`FourSq.lean`, `OLH_cube.lean`). No file imports both members of
  a pair, and this is why there are four `Check_*.lean` files and not one.
* The comments inside the Lean files, and some file and theorem names (`OLH_theorem2.lean`,
  `OLH_corollary1.lean`, `OLH_corollary2.lean`, `OLH_corollary4.lean`,
  `prop2`, `prop5`, `table1_odd_bound`), give theorem and section numbers of earlier drafts of the paper.
  The table above is the current map, and the section "Numbering" below translates the old numbers.
* The files of `fc/`, `r16/`, `r64/` and `r256/` are written by the generators in `../programs`
  (`gen_fc_lean.py`, `gen_rule_lean.py`): the design, then its columns in groups, then the statement.
  The files of `dist/` and `r256/R256_groups.lean` are written by `../programs/distances`.

## Numbering

The paper was shortened to five theorems on 29 November 2026, and later that day Section 4.2 got the
doubling step: Proposition 4 is now the doubling step (`Doubling.lean`), Theorem 3 has the parts (a), (b)
and (c), the quadratic forms are Proposition 5 in Appendix B, and the proof of Theorem 4 with its four
lemmas is in Appendix C. Comments and names in the Lean files use the numbers of the drafts before that.
The statements themselves did not change.

| In comments and names | Current paper |
|---|---|
| Theorem 1 (two-squares law), Corollary 1 | Theorem 1 (a) and the remarks on it |
| Theorem 2 (`theorem2`) | Proposition 5 (Appendix B) |
| Corollary 2 | Theorem 1 (b); its part 4 is Theorem 1 (a) |
| Theorem 3 (16, 28, 29 and 40 runs) | Theorem 2 (a) |
| Theorem 5 (n − 4 columns), Corollary 3 | Theorem 2 (b) for 52 and 56 runs; 32 runs is now Theorem 3 (b), and the designs with 32 and 40 runs stay in the repository |
| Theorem 4 (the rule) | Theorem 3 (a) |
| Theorem 6, Corollary 4 | Theorem 4 (a) |
| Theorem 7 (a), (b) | Theorem 4 (b), (c) |
| Proposition 6 (distances), Corollary 5 | Theorem 5, Corollary 1 |
| Proposition 1 (stacking) | Lemma 1 (Appendix C) |
| Proposition 2 (`prop2`, two circulant blocks) | Proposition 1 |
| Proposition 4 (product) | Lemma 2 (Appendix C) |
| Proposition 5 (`prop5`, four circulant blocks) | Proposition 2 |
| Lemma 1 (q^d runs) | not in the paper, and its Lean proof was removed on 29 November 2026 (commit cf5db55 is the last one with it); the cubes of primes (`exists_cube`) are Lemma 3, and the orthogonal arrays (`oa_isOLH`) are Lemma 4 |
| Lemma 3 (no congruence obstruction) | not in the paper, and its Lean proof was removed on 29 November 2026 (commit cf5db55 is the last one with it) |
| Table 1 (`table1_odd_bound`) | Table 2 |
| Sections 4.2 and 4.5; 4.3; 4.1, 4.4 and 4.6; 4.7 | Sections 4.1; 4.2; 4.3; 5 |
| Section 5 (the conjecture and open questions) | Section 6 |

On 30 November 2026 the distances between runs became a section of their own: Section 4.4 is now
Section 5, and the conjecture and the open questions are Section 6.

`../programs/removed_from_paper.md` has the text that was cut.

## What was compiled where

Lean 4.36.0 and Mathlib v4.36.0 since 29 November 2026; Linux x86-64. Before that the repository was on
Lean 4.24.0 and Mathlib v4.24.0: commit `ceecf92` is the last one of that state, and its copy of this
section has the record of those builds, with the lake build against the official Mathlib on a Mac.

* The move to Lean 4.36.0 needed five changed lines in two files: three `simp only` steps in
  `OLH_upper.lean` and two `simpa` steps in `OLH_law.lean`. No other source file changed.
* On 29 November the 245 files outside `r256/` and `dist/` and the 14 files of `dist/` were compiled with
  Lean 4.36.0 from a copy of this folder, and `Check_main`, `Check_40`, `Check_growth` and `Check_dist`
  were run: `lean_output/` has their output. With Lean 4.36.0 some theorems that the kernel evaluates
  print the three standard axioms where Lean 4.24.0 printed none; no theorem prints anything else.
* `r256/`: all 336 files were compiled with Lean 4.36.0 on 29 November, and `Check_256` was run; its
  output is the same as with Lean 4.24.0. Two or three files were compiled at the same time here, so the
  times of `build.sh` were not measured in one run.
* `mathlib/`: `OLH_dirichlet.lean`, `OLH_primitive.lean`, `OLH_maximin.lean`, `OLH_dist256.lean`, the five
  files of `mathlib/MathlibExt/` and the seven files behind Proposition 5 and Theorem 1 (b) were compiled with
  plain `lean` 4.36.0 against Mathlib v4.36.0 (commit fc4f59e577fe) built from source on the same machine
  (3,829 modules), and `Check_theorem2.lean` was run: `mathlib/Check_theorem2.txt` has its output,
  34 theorems, each with the three standard axioms. `mathlib/build_output.txt` has what the other four
  files printed.
* `mathlib/OLH_circulant.lean`, `OLH_circulant4.lean` and the three example files
  (`OLH_prop2_examples.lean`, `OLH_prop2_40.lean`, `OLH_prop5_examples.lean`) were compiled in the same way
  on 29 November: `mathlib/Check_circulant.txt` and `mathlib/Check_examples.txt` have what they print,
  8 and 44 theorems, each with the three standard axioms.
* `OLH_dprod.lean` and `OLH_h4.lean` (core Lean) and `mathlib/OLH_tournament.lean`, `OLH_paley.lean`,
  `OLH_signs.lean`, `OLH_rate.lean` and `OLH_corollary4.lean` were compiled in the same way on 29 November,
  and `Check_rate.lean` was run: `mathlib/Check_rate.txt` has its output, 21 theorems, each with the three
  standard axioms (23 since `OLH_multiples.lean` was added, see the last but one item).
* `mathlib/OLH_two_squares.lean` was compiled in the same way on 29 November, after
  `Mathlib.NumberTheory.SumTwoSquares` had been built as well, and `Check_two_squares.lean` was run:
  `mathlib/Check_two_squares.txt` has its output, 8 theorems, each with the three standard axioms (11 since
  `OLH_theorem1a.lean` was added, see the last but one item).
* `mathlib/OLH_maximin_converse.lean` and `mathlib/OLH_rule_distance.lean` were compiled in the same way on
  29 November, and `Check_distance.lean` was run: `mathlib/Check_distance.txt` has its output, 9 theorems,
  each with the three standard axioms.
* `RulePlus.lean`, `RulePlusSmall.lean`, `Doubling.lean` and `DoublingRule.lean` (core Lean) and
  `mathlib/OLH_pow2.lean` were compiled in the same way on 29 November. `Check_main` was run again: its
  output is the output of before with the lines of the seventeen new theorems added. `Check_pow2.lean` was run: `mathlib/Check_pow2.txt` has its
  output, 6 theorems, each with the three standard axioms.
* `mathlib/OLH_pow2_distance.lean` was compiled in the same way on 29 November, and `Check_pow2_distance.lean`
  was run: `mathlib/Check_pow2_distance.txt` has its output, 7 theorems, none with an axiom beyond the three
  standard ones.
* `mathlib/OLH_couple.lean` and `mathlib/OLH_couple_examples.lean` were compiled in the same way on 29 November,
  and `Check_couple.lean` was run: `mathlib/Check_couple.txt` has its output, 9 theorems, each with the three
  standard axioms.
* Later on 29 November thirteen files were removed: `OLH_nine.lean` and `OLH_sixteen.lean` (stacking with
  blocks of 9 and of 16 columns, which `OLH_stack.lean` proves for every power of two), `OLH_lattice.lean`,
  `Prod48.lean` to `Prod196.lean` (six products checked directly, seven files), and
  `mathlib/OLH_lemma1.lean`, `OLH_lemma1_array.lean` and `OLH_lemma3.lean` (two lemmas that are no longer in
  the paper), with `mathlib/Check_lemmas.lean`. Commit cf5db55 is the last one that has them.
  `OLH_many.lean` now takes its stacking step from `OLH_stack.lean` (`stack_pow_iter` with c = 4), and
  `mathlib/OLH_maximin_converse.lean` holds the two lemmas that it used from `OLH_lemma1_array.lean`. These
  two files were compiled again with Lean 4.36.0, and so were the new files `mathlib/OLH_theorem1a.lean`
  (Theorem 1 (a) through Proposition 5) and `mathlib/OLH_multiples.lean` (multiples of 16 and of 28). Then
  all 41 files that import `OLH_many.lean`, directly or through other files, were compiled again in
  dependency order, and every `Check_*.lean` file was run again. The output of `Check_main` is the old
  one without the lines of the eleven removed theorems (185 theorems), the outputs of
  `Check_two_squares` and `Check_rate` are the old ones with three and two new theorems, and all other
  outputs are unchanged.
* Not done with Lean 4.36.0: the lake build of `mathlib/run.sh` against the official Mathlib cache. The
  machine that compiled the files cannot reach the Mathlib cache server, so Mathlib was built from source
  there and lake was not used. lake 4.36.0 reads `mathlib/lakefile.toml` and finds the modules of
  `MathlibExt/` as targets; a full `lake build` has not been run, and neither have `mathlib/run_256.sh`
  and `mathlib/run_examples.sh`, which use the search path of the lake project.
