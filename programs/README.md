# Programs

The programs that found the designs, that check what the paper says about single designs, and that
draw the figures. Python 3 with NumPy (the figures also need Matplotlib); the C programs state their
compile command in their first lines. The programs read the designs through `../designs/designs.py`.
None of them is needed to check that a design is an orthogonal Latin hypercube:
`../designs/check_designs.py` does that.

## Checks of statements about single designs

These statements are finite computations. They are checked here, with exact integer arithmetic, and not
in Lean.

| File | What it checks |
|---|---|
| `distances/distances.py` | Section 5: the smallest squared distance between two runs of every design of `../designs`, against the bound 2kS/n of Theorem 5; the designs that attain it, with their classes of runs. At the end: in each of nine designs that attain the bound, among them those that Section 5 names, every two runs are at squared distance 2kS/n or 2S, and both occur. |
| `second_order/second_order.py` | Section 4.1: the largest correlation between a column and a square or a product of two columns is between 0.555 and 0.556 for the design with 16 runs, between 0.475 and 0.476 for 28 runs, between 0.492 and 0.493 for 40 runs and between 0.436 and 0.437 for 52 runs. |
| `growth/couple.py` | Not in the paper (`squares` in `lean/Further.lean`): the coupling of Lin, Mukerjee and Tang (2009) with the designs of the repository as base. Builds the designs with 121, 256, 289, 361, 529, 625, 729 and 841 runs and 96, 224, 216, 280, 432, 468, 616 and 780 columns and checks them against the definition. `python3 couple.py 11 out.txt` writes one of them. The coupling itself is proved in Lean. |
| `two_classes/check_designs.py` | Section 5: the conclusion of Theorem 6 on the twelve designs with n runs and n − 2 columns in `../designs`: equal run lengths, two halves on which every column sums to zero, the inner products. The two designs with 28 runs, which the theorem does not cover, have the same structure. |
| `rule/sanity256.py` | Section 4.2, for the design with 256 runs (`../designs/olh256_254_rule.txt`): of the 32131 pairs of columns, 16256 have one run in every cell of a 16 × 16 grid and 127 put all runs in 16 cells; the largest correlation between a column and a square or a product of two columns is between 0.7405 and 0.7415. |

## `two_circulant/` (Section 4.1)

| File | What it does |
|---|---|
| `tcb.py` | Two circulant blocks with a border: lists the admissible splits of the levels and meets in the middle between the two sequences. `python3 tcb.py 16 7` finds a design with 16 runs and 14 columns at once. |
| `sieve.c` | The search that found the designs `olh40_38_2.txt` to `olh40_38_5.txt` with 40 runs and 38 columns: meet in the middle, cut into residue classes modulo 9. |
| `grid_family.c` | Grid designs (Section 4.1): the designs of Proposition 1 in which b_t is the level congruent to I a_t modulo n + 1. Complete enumeration for 16 and 28 runs (18 designs for each border, and 133), and a Metropolis search, which found `designs/olh40_38.txt`. The usage is in its header. |
| `gauss_rrr.c` | Gaussian-integer $\pi_{n+1}$-factored RRR (Reflect–Reflect–Relax) solver for Grid Designs (`a_t + i b_t = (1 + i)\pi(u_t + i v_t)`, `P_u + P_v = -(n - 1)/3`) with a fused single-pass `float32` warm-started $O(q^2)$ Hungarian 2D assignment projection, transposed DFT tables, exact 1-swap polish, automatic $q \equiv 3 \pmod 4$ parity-aligned quad rotation ($8(n+1)$ PAF divisibility), optional `-p` Paley($q$) locking, and built-in exact 64-bit integer self-verification. Solves $n = 40$ in `0.5–9s` (median `3.0s`, 5/5 seeds on 18 cores). |
| `grid_pt.c` | Lock-free multi-threaded $O(h)$ incremental Metropolis / Parallel Tempering solver for Grid Designs in exact Gaussian-factored `(x_t, y_t)` coordinates with $O(1)$ quad-partner tracking, acceptance-probability LUT, and L1/L2 energy modes. Solves $n = 40$ in `0.6–4.6s` on 18 cores (`~650–830M moves/s`). |
| `gcp_grid_fleet.sh` | Automates a 4-VM `n2-highcpu-96` (384 vCPUs) GCP Spot fleet running a hybrid portfolio of `gauss_rrr.c` and `grid_pt.c` across both admissible 52-run grid borders `(11, 41)` and `(29, 31)`. |
| `grid_family.py` | Checks of Section 4.1 for the grid designs `olh16_14.txt`, `olh28_26.txt` and `olh40_38.txt`: the sequences u and v and their equation, the congruence between the columns j and q + j, the square grid and its smallest distance; the 18 grid designs for each border at 16 runs; with `select`, the second-order correlation of every design in an output file of `grid_family.c` (this chose `olh16_14.txt` among the 72 and `olh28_26.txt` among the 133). |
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

## `complement/` (not in the paper: the runs of a circulant block; a figure that the paper no longer has)

| File | What it does |
|---|---|
| `shadows.py` | For every design in `../designs` with at most 130 runs: the matrix M = S·I − (S/n)·J − X·Xᵀ, which is S times the projection onto the vectors orthogonal to the columns and to the all-ones vector, the number of distinct rows of M and the smallest distance divided by the bound of Theorem 5. For the 43 designs from circulant blocks with a border, M is constant on every block: the runs of a block are pairwise at squared distance exactly 2S. |
| `figure_shadows.py` | Draws `figure_shadows.png`, which was Figure 5 of the paper until 1 December 2026: the points u_i of the second proof of Theorem 5 by Jung's theorem for the designs with 16, 29, 56 and 52 runs. |

## `rule/` (Section 4.2)

| File | What it does |
|---|---|
| `rule.py` | The rule of Theorem 3 (a). `python3 rule.py 4` and `python3 rule.py 8` build and check the designs with 16 and 256 runs (`rule16.npy`, `rule256.npy`); `python3 rule.py 16` checks orthogonality for 65536 runs without building the design. |
| `cyc.py` | The same rule in the cyclic form of the proof in Appendix B and in Lean. `python3 cyc.py 2` and `python3 cyc.py 3` build and check the designs with 16 and 256 runs. |
| `rule_plus.py` | Not in the paper: the rule with a doubling step in the form of contrasts (one more factor at each step), n = 2^(2^k + t) runs and n − 2^(t+1) columns. A Lean proof was in `lean/Theorem3/Plus.lean` until commit `bb6919f`, and the program follows it definition by definition. `python3 rule_plus.py 2 1` builds and checks 32 runs and 28 columns, `2 3` 128 and 112, `3 1` 512 and 508, `3 2` 1024 and 1016; a third argument names a file for the design. |
| `cito.py` | The complex variant for other powers of two. `python3 cito.py 6 3000` finds the design with 64 runs and 60 columns. |
| `doubling_rule.py` | Not in the paper: the start of the doubling step in the notation of Section 4.2. Builds X, Y, S and T for 16 and 256 runs, applies the steps (to 128 and to 512 runs) and checks the hypotheses of the doubling step at every step, and also the classes of runs and the two distances of Section 5. |
| `doubling.py` | The doubling step in matrix form (not in the paper; a Lean proof was in `lean/Theorem3/Doubling.lean` until commit `bb6919f`): checks the hypotheses and the new design at every step, starting from two runs (up to 64 runs and 32 columns) and from the rule with 16 and 256 runs. |
| `check_pow2_n4.py` | Section 4.2, the remark on the other powers of two (the paper names these designs and does not use them): builds the designs with n − 4 columns for 32, 64, 128, 512, 1024, 2048 and 4096 runs from their sequences and shifts as full matrices and checks each against the definition, with the two distances of Section 5. They are not in Lean. Needs numpy; about 5 s. |
| `pow2_variants.py` | Computations only, no proof and not in Lean: weighted complementary sequences in 4 × 4 and 8 × 8 arrangements, with shifts found at random. They give 60 columns for 64 runs and 120 for 128 runs, where the rule with more factors (`rule_plus.py`) gives 56 and 112; with the argument `big` also 4092 columns for 4096 runs, and the two conditions (no design is built) for 2^17 and 2^24 runs with n − 4 columns. |
| `pow2_records.py` | Zero-dependency Python 3 verifier for the three n − 4 power-of-two designs with 128, 1024 and 2048 runs (Section 4.2, the remark on the other powers of two; Theorem 3 (d) of the paper until 1 December 2026) in the 4 × 4 pure-circulant array `three(x1, x2, x3)`, using deterministic full-rank shifts; `--export-128` writes `designs/olh128_124_rule.txt`. |
| `verify_pow2_exact.c` | Multi-threaded exact 64-bit integer verifier for the full matrices of `OLH(128, 124)`, `OLH(1024, 1020)` and `OLH(2048, 2044)`: checks every column permutation, every column inner product (XᵀX = S·I), and all n(n−1)/2 pairwise squared row distances against the exact Theorem 5 maximin bound {2kS/n, 2S}. |
| `solve_exact_triples.c` | Exact 2-signing `(x(1), x(-1))` partition + meet-in-the-middle solver for aperiodic and cyclic-mod-d weighted complementary triples: proves non-existence of aperiodic triples at m = 6 and m = 10, finds the cyclic mod-5 triples T_5(10) for OLH(1024, 1020), and finds aperiodic triples T(7), T(11). |

## `distances/jung.py` (not in the paper)

The second proof of Theorem 5 by Jung's theorem, which the paper had until 1 December 2026 and which is
not in Lean: the projection onto
the space orthogonal to the columns and the all-ones vector, the bound that Jung's theorem gives and the
case of equality, checked with exact arithmetic on the 58 designs of `../designs`, 20 of which attain the
bound. Jung's theorem itself is not checked.

## `upper_bounds/` (Section 1.2)

| File | What it does |
|---|---|
| `butler_check.py` | The Latin hypercubes of Butler (2001) for prime n, in the form given by Wang, Xiao and Mandal (arXiv:2010.09154): for every prime from 7 to 61 their columns are correlated, with correlations up to 0.11 (Section 1.2). They are orthogonal for a trigonometric model, not in the sense of the paper. |

## `permutohedron/`

`figure_permutohedron.py` draws Figure 1 of the paper (`figure_permutohedron.png`): the 24 vectors with the
entries −3, −1, 1, 3 in some order, as the vertices of a truncated octahedron in the space of vectors that sum
to zero, with the two orthogonal columns (−3, −1, 1, 3) and (−1, 3, −3, 1) marked. The script checks that there
are 24 vertices and 36 edges and that the two marked vectors are orthogonal. Needs numpy and matplotlib.

## `simplex/`

`figure_simplex.py` draws Figure 2 of the paper, the design with 4 runs and 2 columns as the shadow of a regular
tetrahedron (`figure_simplex.png`). The runs of any design with orthogonal zero-sum columns are the orthogonal projection of
a regular simplex with n vertices and squared edge 2S; here the third coordinate is √5·e_i with e = (1, −1, −1, 1),
the two classes of Theorem 6, and the two opposite edges of the tetrahedron that join runs of the same class
become the diagonals of the square. The script checks the orthogonality, the zero sums and that the six
squared edges are 40.

## `cube/`

`figure_cube.py` draws Figure 3 of the paper (`figure_cube.png`): the 8 corners of a cube seen along the
direction (1, 2, 4), at the heights −7, −5, …, 7 (Proposition 2 for m = 3). The script checks the eight heights.

## `wheels/`

`figure_wheels.py` draws Figure 4 of the paper (`figure_wheels.png`): the rule of Theorem 3 for 16 runs as weights
on two wheels of seven contrasts each, with the columns u(1) and u(τ). The script checks that the 14 weight
vectors u(g), v(g) are mutually orthogonal and that each uses the weights 1, 2, 4, 8 up to sign.
