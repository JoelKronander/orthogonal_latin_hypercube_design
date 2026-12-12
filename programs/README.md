# Programs

The programs that found the designs, that check what the paper says about single designs, and that
draw the figure. Python 3 with NumPy (the figures also need Matplotlib); the C programs state their
compile command in their first lines. The programs read the designs through `../designs/designs.py`.
None of them is needed to check that a design is an orthogonal Latin hypercube:
`../designs/check_designs.py` does that.

## Checks of statements about single designs

These statements are finite computations. They are checked here, with exact integer arithmetic, and not
in Lean.

| File | What it checks |
|---|---|
| `distances/distances.py` | Section 5: the smallest squared distance between two runs of every design of `../designs`, against the bound 2kS/n of Theorem 4; the designs that attain it, with the parts into which their runs split. At the end: in each of eight designs that attain the bound, among them those that Section 5 names, every two runs are at squared distance 2kS/n or 2S, and both occur. |
| `second_order/second_order.py` | Not in the paper (until 12 December 2026 in Sections 4.1 and 5): the largest correlation between a column and a square or a product of two columns is between 0.555 and 0.556 for the design with 16 runs, between 0.475 and 0.476 for 28 runs, between 0.492 and 0.493 for 40 runs and between 0.436 and 0.437 for 52 runs. For these four designs the sum of the squared inner products of a column with a product of two columns, over all ordered triples of columns, is (n − 2)(n − 4)S³/n, the bound of `second_order_bound` in `../lean/FurtherDistances.lean`, which Section 5 mentions. |
| `two_classes/check_designs.py` | Section 5: the conclusion of Theorem 5 on the twelve designs with n runs and n − 2 columns in `../designs`: equal run lengths, two halves on which every column sums to zero, the inner products. The two designs with 28 runs, which the theorem does not cover, have the same structure. At the end, two examples that the paper printed until 12 December 2026: an array with four rows which shows that the squarefree condition of Theorem 5 cannot be dropped, and that on the design with 52 runs the first-order model fits x_1 x_2 − x_1 x_25 exactly. |
| `rule/sanity256.py` | Not in the paper (until 12 December 2026 in Section 4.2). For the design with 256 runs of the earlier form of the rule (`rule.py`; `../designs/olh256_254_rule.txt`): of the 32131 pairs of columns, 16256 have one run in every cell of a 16 × 16 grid and 127 put all runs in 16 cells; these 127 pairs are the columns u(g) and v(g τ^(−2)) of the rule, with 16 runs in each cell; the largest correlation between a column and a square or a product of two columns is between 0.7385 and 0.7395; the sum of the cubes of the inner products of the runs is the bound of `second_order_bound`. |
| `rule/fields256.py` | Not in the paper: the same for every choice of τ, that is, for each of the 18 irreducible polynomials of degree 7. Every design is an orthogonal Latin hypercube; each has 127 pairs of columns with all runs in 16 cells; the pairs with one run in every cell number 10160 to 16256, and the largest correlation is between 0.7385 and 0.7550; the τ of `rule.py`, τ⁷ = τ⁶ + τ³ + τ + 1, has 16256 pairs and the smallest correlation of the 18. |

## `two_circulant/` (Section 4.1)

| File | What it does |
|---|---|
| `tcb.py` | Two circulant blocks with a border: lists the admissible splits of the levels and meets in the middle between the two sequences. `python3 tcb.py 16 7` finds a design with 16 runs and 14 columns at once. |
| `sieve.c` | The search that found the designs `olh40_38_2.txt` to `olh40_38_5.txt` with 40 runs and 38 columns: meet in the middle, cut into residue classes modulo 9. |
| `grid_family.c` | Grid designs (not in the paper; `../lean/Remarks.lean` has the general statements): the designs of Proposition 1 in which b_t is the level congruent to I a_t modulo n + 1. Complete enumeration for 16 and 28 runs (18 designs for each border, and 133), and a Metropolis search, which found `designs/olh40_38.txt`. The usage is in its header. |
| `grid_family.py` | Checks for the grid designs `olh16_14.txt`, `olh28_26.txt` and `olh40_38.txt`: the sequences u and v and their equation, the congruence between the columns j and q + j, the square grid and its smallest distance; the 18 grid designs for each border at 16 runs; with `select`, the second-order correlation of every design in an output file of `grid_family.c` (this chose `olh16_14.txt` among the 72 and `olh28_26.txt` among the 133). |
| `brute.c` | Reference count for `sieve.c` at 16 and 28 runs. |
| `sieve3.c` | The search that found the design with 52 runs and 50 columns (`designs/olh52_50.txt`, 1 December 2026): the search of `sieve.c` with finer classes (residues modulo 27) and a spectral test, with AVX-512 and AVX2 code for 52 runs. The header of the file has the method and the options. Checked on 1 December 2026 with the options that `class_of.py` prints: it finds the design with 52 runs again in its class (class 3023943224 for the border (11, 41); one second after a set-up of one minute on two cores), and each of the four designs `designs/olh40_38*.txt` again in its class. |
| `class_of.py` | The class of `sieve3.c` that holds a given solution or design, as the options that search exactly this class; used for the check just described. |
| `run_ec2.sh`, `gcp_fleet.sh`, `RUN_52.md` | Runs the search of `sieve3.c` for 52 runs so that it survives being stopped (GCP Spot VMs, AWS EC2 Spot Instances, or any Linux machine), automates a multi-VM GCP Spot fleet, and documents how to replicate the experiment. Tested live on GCP (`n2-highcpu-96` Spot fleet) and AWS (`c8a.4xlarge` benchmark). |
| `check_solution.py` | Exact check of the solutions that `sieve.c` and `sieve3.c` print; writes each design to a file. |

## `four_circulant/` (not in the paper: the designs from four circulant blocks)

| File | What it does |
|---|---|
| `border.py`, `border8.py` | Borders with four and with eight rows. |
| `border6.py`, `enum6all.py`, `enum6v.py` | Borders with six rows: the search that finds none for n ≡ 3 (mod 4), 19 ≤ n ≤ 63. |
| `enum7.py`, `enum7s.py`, `enumf.py` | Borders with seven rows (and with any odd number of rows) when the level 0 lies inside a sequence. |
| `comp11.py` | The border with eleven rows for 59 runs. |
| `fc.c`, `mitm.c`, `small.py` | Searches for the four sequences once the border is fixed (`mitm.c`: meet in the middle; `small.py`: block order at most 5). |
| `fc2.py`, `fc_build.py`, `run7.py`, `run11.py` | Drivers: border → sequences → design → check. `run7.py` and `run11.py` expect `mitm` compiled next to them (`cc -O3 -o mitm mitm.c`). The search for the sequences is randomised: whether a run finds a design depends on the seeds and on the parameters L, m1 and trials. `python3 enum7.py 27; python3 run7.py 27` finds a design with 27 runs and 20 columns at once. |

## `compare/` (not in the paper: our designs against other Latin hypercubes)

| Program | What it does |
|---|---|
| `compare.py` | Writes `../designs/COMPARISON.md`: the measures of `../designs/metrics.py`, and the largest correlation between two columns, for our designs with 16, 28, 40 and 52 runs and for Latin hypercubes of the same size optimised for the MaxPro criterion of Joseph, Gul and Ba (2015), for the criterion φ_p of Morris and Mitchell (1995), and by `scipy.stats.qmc.LatinHypercube` (`optimization='random-cd'`); and for the designs of the rule and the orthogonal Latin hypercube of Sun, Liu and Lin (2009) with 16 to 512 runs. The two optimisations are our own simulated annealing (3 million moves a run), not the R packages of those papers; `--make` runs them again (ten minutes, needs scipy) and rewrites the files `maxpro_*.txt`, `maximin_*.txt`, `scipy_*.txt` of the folder; `--check` computes the tables again from these files. Needs numpy. |

## `rule/` (Section 4.2)

| File | What it does |
|---|---|
| `pairing_rule.py` | The rule of Theorem 3 (a) as Section 4.2 prints it, the pairing form: C_j = χ(0, τ^j), D_j = χ(1, τ^(j+h−1)), U_j = C_j + 2D_j, V_j = 2C_j − D_j, and then for r = 1, 2, 4, …, h/2 the step U_j ← U_j + 4^r V_(j−r), V_j ← 4^r U_j − V_(j−r). `python3 pairing_rule.py` builds the designs with 4, 16 and 256 runs and checks each against the definition (levels, orthogonality), with the two halves and the two distances of Section 5, and checks a sample of 12 columns for 65536 runs. Lean proves Theorem 3 (a) for the form with two polynomials (`rule.py`), so this program is the check of the printed form. Needs numpy; a few seconds. |
| `rule.py` | The rule in the form with two polynomials, which the paper printed until 12 December 2026 and for which Lean proves Theorem 3 (a): u(g) = Σ_e [p_e χ(0, g τ^(−e)) − q_e χ(1, g τ^e)] and v(g) = Σ_e [q_e χ(0, g τ^(−e)) + p_e χ(1, g τ^e)]. `python3 rule.py 4` and `python3 rule.py 8` build and check the designs with 16 and 256 runs (`rule16.npy`, `rule256.npy`), and with a file name as a second argument write them as text (`../designs/olh16_14_rule.txt`, `olh256_254_rule.txt`); `python3 rule.py 16` checks orthogonality for 65536 runs without building the design. |
| `cyc.py` | The form with two polynomials in the cyclic form of the proof in Lean. `python3 cyc.py 2` and `python3 cyc.py 3` build and check the designs with 16 and 256 runs. |
| `rule_plus.py` | Not in the paper and not in Lean: the rule with one more factor at each step (a doubling step in the form of contrasts), n = 2^(2^k + t) runs and n − 2^(t+1) columns. `python3 rule_plus.py 2 1` builds and checks 32 runs and 28 columns (`designs/olh32_28_rule.txt`), `3 1` 512 and 508 (`designs/olh512_508_rule.txt`), `2 3` 128 and 112, `3 2` 1024 and 1016; a third argument names a file for the design. |
| `cito.py` | The complex variant for other powers of two. `python3 cito.py 6 3000` finds the design with 64 runs and 60 columns. |
| `check_pow2_n4.py` | Not in the paper: builds the designs with n − 4 columns for 32, 64, 128, 512, 1024, 2048 and 4096 runs from their sequences and shifts as full matrices and checks each against the definition, with the two distances of Section 5; checks that `designs/olh128_124_rule.txt` is its design for 128 runs. `--export 7 OUT` writes the design for 2^7 runs to a file. They are not in Lean. Needs numpy; about 5 s. |
| `pow2_variants.py` | Computations only, no proof and not in Lean: weighted complementary sequences in 4 × 4 and 8 × 8 arrangements, with shifts found at random. They give 60 columns for 64 runs and 120 for 128 runs, where the rule with more factors (`rule_plus.py`) gives 56 and 112; with the argument `big` also 4092 columns for 4096 runs, and the two conditions (no design is built) for 2^17 and 2^24 runs with n − 4 columns. |
| `solve_exact_triples.c` | Exact 2-signing `(x(1), x(-1))` partition + meet-in-the-middle solver for aperiodic and cyclic-mod-d weighted complementary triples: proves non-existence of aperiodic triples at m = 6 and m = 10, finds the cyclic mod-5 triples T_5(10) for OLH(1024, 1020), and finds aperiodic triples T(7), T(11). |

## `upper_bounds/` (not in the paper: published designs and exact upper-bound verifications)

| File | What it does |
|---|---|
| `butler_check.py` | The Latin hypercubes of Butler (2001) for prime n, in the form given by Wang, Xiao and Mandal (arXiv:2010.09154): for every prime from 7 to 61 their columns are correlated, with correlations up to 0.11. They are orthogonal for a trigonometric model, not in the sense of the paper, so the table of `../designs/README.md` does not count them. |
| `rational_bound.py` | The bound r(n) that rational quadratic forms give for the number of columns: the largest k for which ℚⁿ has k mutually orthogonal vectors of squared length S = n(n² − 1)/3 that are orthogonal to the all-ones vector. It is computed from Hilbert symbols (the Hasse–Minkowski theorem) and is n − 1, n − 2, n − 3 or n − 4. The program compares it with the rules of `../lean/Theorem1.lean`, `../lean/OddBounds.lean` and `../lean/TighterBounds.lean`, written as the Lean theorems state them: they give exactly r(n) at each of the 3749 run sizes 3 ≤ n ≤ 5000 with n ≢ 2 (mod 4). Without `TighterBounds.lean` they are one column above r(n) at 72 of them, the first at 369, 419 and 507 runs. The two bounds in Lean that use integer entries are left out and go below r(n) at 32 run sizes (9, 81, 99, …). A computation up to 5000, not a proof for all n. `python3 rational_bound.py`, under a second. |
| `olh8_5_check.cpp` | Exhaustive exact proof that no OLH(8, 5) exists, reproving k\*(8) = 4 (~0.02 s). Classifies the rank-2 integral complement lattice H = Cᵀ G C (2 reduced primitive forms of det 21, 107 complement matrices C), enumerates all orthogonal Latin columns over 8!/2 permutations, and runs exact bitset clique search (recovering 516 verified OLH(8, 4) witnesses in complements and 0 OLH(8, 5)). `--audit` cross-checks brute-force 8!/2 parity. |
| `olh9_6_check.cpp` | Exhaustive exact proof that no OLH(9, 6) exists, reproving k\*(9) = 5 (~0.25 s multi-threaded). Classifies the rank-2 integral complement lattice H = Cᵀ G C with H ≡ J₉ (mod 3) (3 reduced primitive forms, 2,676 complement matrices C), enumerates all orthogonal Latin columns over 9!/2 permutations, and runs exact bitset clique search (0 OLH(9, 6)). `--audit` cross-checks brute-force 9!/2 parity on all 3 forms and recovers a verified OLH(9, 5) witness through the same pipeline. |
| `olh11_9_check.cpp` | Exhaustive exact proof that no OLH(11, 9) exists, settling k\*(11) = 8 together with `../designs/olh11_8.txt` (~0.5 s on 12 cores). Verifies all three norm-10 complement cases, the length-9 doubly-even binary code lemma (max support 8), the 7 canonical Case C columns, and exact clique counts across all 7 graphs (finding 25 verified OLH(11, 8) designs and 0 OLH(11, 9)). `--audit` also verifies the enumeration against a brute-force 11! scan. |
| `olh11_u11_census.cpp` | Independent finite-field proof of k\*(11) = 8 and complete universe classification of all OLH(11, 8) designs (~8 s on 18 cores). Enumerates all 763 S₁₁-orbits of maximal 5D totally isotropic subspaces U₁₁ ≤ 𝔽₁₁¹¹ containing **1**, self-certified to the exact last integer by the Orthogonal Grassmannian Mass Formula Σ (11! / \|Aut(Uᵢ)\|) = 28,552,602,816, and solves exact 8- and 9-cliques on every orbit: proves exactly 57 inequivalent OLH(11, 8) designs exist in the universe (all with \|Aut\| = 1 and 0 with an all-zero centre run, globally confirming Evangelaras 2016) and 0 OLH(11, 9). `--audit` verifies S₁₁-invariance and recovers `../designs/olh11_8.txt`. |
| `olh12_9_check.cpp` | Exhaustive exact proof that no OLH(12, 9) exists, settling k\*(12) = 8 together with `../designs/olh12_8.txt` (~2.5 min on 12 ARMv8.2+ cores, with portable scalar fallback). Classifies the rank-2 integral complement lattice H = Cᵀ G C (2 reduced primitive forms of det 429 up to GL₂(ℤ), 112 complement matrices C), then runs exact 6+6 meet-in-the-middle, lossless Aut(C) × {±1} orbit reduction with row-norm pruning, and exact bitset 8-clique search across all 112 cases (0 solutions). `--audit` verifies zero-MITM brute DFS and positive-witness recovery of `../designs/olh12_8.txt`. |
| `olh13_9_check.cpp`, `run_u13_worker.sh`, `gcp_fleet_13.sh` | Sharded, mass-certified Orthogonal Grassmannian solver for OLH(13, 9) (AVX-512 VNNI+VPOPCNTDQ on x86-64, NEON SMMLA on ARM64, portable scalar fallback) and GCP Spot fleet automation. Stage 1 enumerates all 9,045,907 S₁₃-orbits of maximal 6D totally isotropic subspaces U₁₃ ≤ 𝔽₁₃¹³ containing **1** (253,547 with \|Aut\| > 1), certified to exact mass 55,476,773,037,482,720 = \|OG(5, 11, 𝔽₁₃)\|, and sorts descending by exact Latin-line count L(U₁₃) (max L = 480, med L = 108). Stage 2 found five exact OLH(13, 9) designs in the top-L tail within 17 minutes across four `n2-highcpu-96` Spot VMs (first hit at 3.7 min in orbit `idx=15675`, L = 148), settling k\*(13) = 9 (`../designs/olh13_9.txt` and `kstar_13` in `../lean/ExactKStar.lean`). `--audit` verifies high-symmetry canonicalization, bit-for-bit SIMD dot products, and exact clique counts on `olh13_8.txt`. |
| `verify_kstar.py` | One-command exact verifier for all proved k\*(n) values in the repository: checks all 16 finite k\*(n)-attaining designs in `../designs/` with exact integer arithmetic, compiles and runs the fast C++17 upper-bound verifiers (`olh8_5_check.cpp`, `olh9_6_check.cpp`, `olh11_9_check.cpp`, `olh11_u11_census.cpp`), and prints the master exact-k\* summary table. Pass `--full` to also run `--audit` on every C++ verifier and `olh12_9_check.cpp`. |

## `simplex/`

`figure_simplex.py` draws Figure 1 of the paper, the design with 4 runs and 2 columns as the shadow of a regular
tetrahedron (`figure_simplex.png`). The runs of any design with orthogonal zero-sum columns are the orthogonal projection of
a regular simplex with n vertices and squared edge 2S; here the third coordinate is √5·e_i with e = (1, −1, −1, 1),
the two parts of Theorem 5, and the two opposite edges of the tetrahedron that join runs of the same part
become the diagonals of the square. The script checks the orthogonality, the zero sums and that the six
squared edges are 40.

## `cube/`

`figure_cube.py` draws a figure that the paper had until 12 December 2026 (`figure_cube.png`): the 8 corners of a cube seen along the
direction (1, 2, 4), at the heights −7, −5, …, 7 (Proposition 2 for m = 3). The script checks the eight heights.

## `wheels/`

`figure_wheels.py` draws a figure that the paper had until 12 December 2026 (`figure_wheels.png`): the rule for 16 runs, in the form with two polynomials, as weights
on two wheels of seven contrasts each, with the columns u(1) and u(τ); v(g) uses the same slots as u(g). The script checks that the 14 weight
vectors u(g), v(g) are mutually orthogonal and that each uses the weights 1, 2, 4, 8 up to sign.
