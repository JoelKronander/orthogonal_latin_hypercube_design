# Programs

The programs that found or checked the designs, as they were run. Python 3 with NumPy; the C programs
state their compile command in their first lines. None of them is needed to check a design: the Lean
files in `../lean` and `../designs/check_designs.py` do that. The scripts `gen_*.py` write Lean files
from the files in `../designs`; run without arguments, each writes the file that is in `../lean`.

## `two_circulant/` (Section 4.1)

| File | What it does |
|---|---|
| `tcb.py` | Two circulant blocks with a border: lists the admissible splits of the levels and meets in the middle between the two sequences. `python3 tcb.py 16 7` finds a design with 16 runs and 14 columns at once. |
| `sieve.c` | The search that found the designs with 40 runs and 38 columns: meet in the middle, cut into residue classes modulo 9. |
| `brute.c` | Reference count for `sieve.c` at 16 and 28 runs. |
| `sieve3.c` | The same search with finer classes (residues modulo 27) and a spectral test, written for 52 runs and 50 columns. A design with these numbers was found on 1 December 2026 by an optimised version of this search (`designs/olh52_50.txt`, checked in Lean in `theorem2_a`); that version is not in the repository yet, and the file here is the program before the optimisation. Tested against `sieve.c`: at 28 runs it gives the same complete solution lists for two splits (264 and 126 solutions, every class searched); at 40 runs it gives the same number of arrangements in a class and finds each of the four designs `designs/olh40_38*.txt` again in its class. Built with `-DCHECK` it tests every arrangement against the definition, and every arrangement that the spectral test drops against the bound in double precision. Measured on two cloud cores at 52 runs: 2.1 core-seconds for a class of 4.2·10⁸ arrangements (2·10⁸ per core-second), 0.75 GB per thread; the header of the file has the method and the options. |
| `class_of.py` | The class of `sieve3.c` that holds a given solution or design; used for the test just described. |
| `run_ec2.sh`, `RUN_52.md` | Runs the search of `sieve3.c` for 52 runs so that it survives being stopped (written for an AWS EC2 Spot Instance; works on any Linux machine), and the instructions. Tested here against a stand-in for the EC2 metadata service; not run on AWS. |
| `check_solution.py` | Exact check of the solutions that `sieve.c` prints; writes the design files. |
| `gen_run40_lean.py` | Writes the four designs with 40 runs as Lean files (`lean/Designs/TwoCirculant40.lean` and `40b`, `40c`, `40d`) from `designs/olh40_38*.txt`. |
| `circm.c` | The cyclic designs (no longer in the paper, see `removed_from_paper.md`): exact search with a cyclic group acting on the columns. |
| `gen_two_circulant_lean.py` | Writes the designs with 15 to 29 runs as a Lean file (`lean/Designs/TwoCirculant.lean`) from `designs/all_designs.json`. |
| `gen_examples1.py` | Writes `lean/Theorem2/Examples1.lean` and `Examples1_40.lean`: each design from two circulant blocks is the design of Proposition 1 for its sequences and border, and conditions (i) to (iii) hold. |

## `four_circulant/` (Section 4.1, Appendix A)

| File | What it does |
|---|---|
| `border.py`, `border8.py` | Borders with four and with eight rows. |
| `border6.py`, `enum6all.py`, `enum6v.py` | Borders with six rows: the search that finds none for n ≡ 3 (mod 4), 19 ≤ n ≤ 63. |
| `enum7.py`, `enum7s.py`, `enumf.py` | Borders with seven rows (and with any odd number of rows) when the level 0 lies inside a sequence. |
| `comp11.py` | The border with eleven rows for 59 runs. |
| `fc.c`, `mitm.c`, `small.py` | Searches for the four sequences once the border is fixed (`mitm.c`: meet in the middle; `small.py`: block order at most 5). |
| `fc2.py`, `fc_build.py`, `run7.py`, `run11.py` | Drivers: border → sequences → design → check. `run7.py` and `run11.py` expect `mitm` compiled next to them (`cc -O3 -o mitm mitm.c`). The search for the sequences is randomised: whether a run finds a design depends on the seeds and on the parameters L, m1 and trials. `python3 enum7.py 27; python3 run7.py 27` finds a design with 27 runs and 20 columns at once. |
| `gen_fc_lean.py` | Writes the 27 designs of the paper as Lean files (`lean/Designs/FourCirculant/Run<n>.lean`) from `designs/designs_fc.json`. |
| `gen_examples2.py` | Writes `lean/Theorem2/Examples2.lean`: each of the 27 designs is the design of Proposition 2 for its sequences and border, and conditions (i) to (iii) hold. |

## `complement/` (Section 5: Figure 1 and the remark on circulant blocks)

| File | What it does |
|---|---|
| `shadows.py` | For every design in `../designs` with at most 130 runs: the matrix M = S·I − (S/n)·J − X·Xᵀ, which is S times the projection onto the vectors orthogonal to the columns and to the all-ones vector, the number of distinct rows of M and the smallest distance divided by the bound of Theorem 5. For the 40 designs from circulant blocks with a border, M is constant on every block: the runs of a block are pairwise at squared distance exactly 2S. |
| `figure_shadows.py` | Draws Figure 1 of the paper (`figure_shadows.png`): the points u_i of the proof of Theorem 5 for the designs with 16, 29, 56 and 52 runs. |

## `eleven_runs/` (not in the paper)

Is there an orthogonal Latin hypercube with 11 runs and 9 columns? The paper leaves k\*(11) = 8 or 9 open.

| File | What it does |
|---|---|
| `search11.py` | Uses `vector_11` (`lean/Theorem6/OddRuns.lean`): with centred levels −5, …, 5, a design with 9 columns has X·Xᵀ = 110·I − 10·J − 11·s·sᵀ for an integer vector s with sum 0 and sum of squares 10. There are three such s up to order and sign. For each, an exhaustive search for 9 mutually orthogonal columns that are permutations of the levels and orthogonal to s; one run is put in a normal form first. Result: none (2.5 minutes). |
| `brute11.c` | The same search by plain enumeration, without the normal form and without the lengths of the runs: 1,465,344, 1,411,200 and 1,267,200 admissible columns for the three vectors s. Result: none (3 minutes). |
| `brute.c` | The same engine with no vector s: all permutations of the levels. It gives k\*(4) = 2, k\*(5) = 2, k\*(7) = 3, k\*(8) = 4 and k\*(9) = 5, the known values, and for 11 runs and 9 columns it is a search that uses no theory at all (210,240 columns orthogonal to the first one). |

## `two_classes/` (Theorem 6, Section 5)

| File | What it does |
|---|---|
| `check_designs.py` | Checks the statement of Theorem 6 (`theorem6` in `lean/Theorem6.lean`) on the eight designs with n runs and n − 2 columns in `../designs`: equal run lengths, two halves, the inner products. The design with 28 runs, which the theorem does not cover, has the same structure. |
| `test_general.py` | Tests the argument of Theorem 6 (`lean/Theorem6/TwoClasses.lean`) on integer arrays that are not Latin hypercubes (n = 4 and n = 8 rows, n − 2 orthogonal columns of odd entries with squared length nA and sum zero), by exhaustive search for n = 4 and A < 60 and on up to 400 arrays for each A ≤ 11 at n = 8. When A is odd and squarefree, all 818 arrays have two classes; when A is even, or odd and not squarefree, arrays without two classes occur. |
| `levels8.py` | All arrays with 8 rows and 6 mutually orthogonal columns whose columns are permutations of a symmetric set of 8 odd levels, for every such set with levels up to 41. When (p₁² + p₂² + p₃² + p₄²)/4 is squarefree, all 932 arrays have two classes. When it is not, 548 of 1180 arrays do not: 540 have a seventh orthogonal column, and 8 (levels ±5, ±7, ±11, ±17) have neither. So Theorem 6 needs its hypothesis for other level sets. |
| `patterns28.py` | The vectors s that `odd_vector_28` (`lean/Theorem6/General.lean`) leaves open for a design with 28 runs and 26 columns: 66 multisets of absolute values, 1469 with signs; only s = ±3 gives two classes. |
| `switching.py` | Reflecting a set of runs through its mean keeps the columns orthogonal, and keeps them permutations of the levels when the set is symmetric about its mean in every column. From a design with two classes and three runs it would give the mildest vector s of `patterns28.py` that is not ±3. No set of 3 to 6 runs of the designs in `../designs` with n − 2 columns can be switched (3 or 4 runs for 40 runs). |

## `rule/` (Section 4.2)

| File | What it does |
|---|---|
| `rule.py` | The rule of Theorem 3 (a). `python3 rule.py 4` and `python3 rule.py 8` build and check the designs with 16 and 256 runs (`rule16.npy`, `rule256.npy`); `python3 rule.py 16` checks orthogonality for 65536 runs without building the design. |
| `cyc.py` | The same rule in the cyclic form that the Lean proof uses. |
| `rule_plus.py` | Theorem 3 (b), with the doubling step in the form of contrasts (one more factor at each step): n = 2^(2^k + t) runs and n − 2^(t+1) columns, built definition by definition as in `lean/Theorem3/Plus.lean`. `python3 rule_plus.py 2 1` builds and checks 32 runs and 28 columns, `2 3` 128 and 112, `3 1` 512 and 508, `3 2` 1024 and 1016; a third argument names a file for the design. |
| `cito.py` | The complex variant for other powers of two. `python3 cito.py 6 3000` finds the design with 64 runs and 60 columns. |
| `doubling_rule.py` | The start of the doubling step in the notation of Section 4.2: builds X, Y, S and T as in the proof of Theorem 3 (b) for 16 and 256 runs, applies the steps (to 128 and to 512 runs) and checks the hypotheses of Proposition 4 at every step, and also the classes of runs and the two distances of Section 5. |
| `doubling.py` | Proposition 4, the doubling step as a statement about matrices (`lean/Theorem3/Doubling.lean`): checks the hypotheses and the new design at every step, starting from two runs (up to 64 runs and 32 columns) and from the rule with 16 and 256 runs. |
| `pow2_variants.py` | Computations only, no proof and not in Lean: weighted complementary sequences in 4 × 4 and 8 × 8 arrangements, with shifts found at random. They give 60 columns for 64 runs and 120 for 128 runs, where the rule with more factors (`rule_plus.py`) gives 56 and 112; with the argument `big` also 4092 columns for 4096 runs, and the two conditions (no design is built) for 2^17 and 2^24 runs with n − 4 columns. |
| `sanity256.py` | The checks of the 256-run design quoted in Section 4.2 (run `rule.py 8` first). |
| `blocks.py` | The proof of Theorem 3 (a) in the paper: the coefficient matrix of the rule is the array of Proposition 1 without a border, with circulant blocks A = p(T⁻¹) and B = M_(1/γ) q(T⁻¹), and AAᵀ + BBᵀ is (4^m − 1)/3 times the identity. `python3 blocks.py 4` and `python3 blocks.py 8` check it for 16 and 256 runs. |
| `gen_rule_lean.py` | Writes the Lean files of the design with 64 runs and 60 columns (`lean/Designs/Run64.lean` and `lean/Designs/Run64/`) from `designs/olh64_60_rule.txt`. |

## `distances/` (Section 5)

| File | What it does |
|---|---|
| `distances.py` | The smallest squared distance between two runs of every design of `../designs`, against the bound 2kS/n of Theorem 5; lists the designs that attain it and their classes of runs. |
| `jung.py` | The steps of the proof of Theorem 5 in the paper (projection onto the space orthogonal to the columns and the all-ones vector, the bound that Jung's theorem gives, the case of equality), checked with exact arithmetic on every design of `../designs` with at most n − 2 columns: 170 designs, 17 of which attain the bound. Jung's theorem itself is not checked. |
| `gen_dist4_lean.py` | Writes the Lean files of `lean/Designs/Distances` for the designs with n − 4 columns for 32, 40, 56 and 64 runs. |

## Other folders

| File | What it does |
|---|---|
| `growth/couple.py` | The coupling of Lin, Mukerjee and Tang (2009) with the designs of the repository as base (`lean/Remarks/Couple.lean`): builds the designs with 121, 256, 289, 361, 529, 625, 729 and 841 runs and 96, 224, 216, 280, 432, 468, 616 and 780 columns and checks them with exact integer arithmetic. `python3 couple.py 11 out.txt` writes one of them. |
| `growth/cube_lemma_check.py` | Builds and checks the designs with q^d runs of the general cube lemma (no longer in the paper, see `removed_from_paper.md`) in eight cases, and the designs of Lemma 4 in three. |
| `upper_bounds/butler_check.py` | The Latin hypercubes of Butler (2001) for prime n, in the form given by Wang, Xiao and Mandal (arXiv:2010.09154): for every prime from 7 to 61 their columns are correlated, with correlations up to 0.11 (Section 1.2). They are orthogonal for a trigonometric model, not in the sense of the paper. |
| `exhaustive/README.md` | The exhaustive searches for 11 and 12 runs (no design with 9 columns). They are outside the paper, which proves 8 ≤ k\* ≤ 9 for both run sizes. |
| `exhaustive/exh.c` | The C program of these searches: exhaustive search over all columns orthogonal to a first column. |
| `exhaustive/classes2.py` | Counts the classes of designs with two columns by brute force over all orders of the second column: 23, 125 and 845 for 7, 8 and 9 runs (the controls of the searches). |
| `exhaustive/exh_ord.c`, `listcheck.py` | Cross-checks of a second, independent search program in its own vertex order, and of its list of designs. That program (Rust) and its logs are no longer in the repository; they are in its history up to commit 43dee8f. |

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

## `tile_blocks/` (an idea, not in the paper)

`tile_test.py` tests Proposition 1 with blocks that shift in two directions (a 3 × 3 tile, the group Z_3 × Z_3)
against the circulant blocks of the paper (a ring of 9, the group Z_9), for block size 9. For random admissible
splits of the levels into a, b and the border it counts the arrangements (a, b) that satisfy
P_a(s) + P_b(s) = −ΣV² for every non-zero shift, for both kinds of block, and it builds one full design with
tile blocks and checks it (columns are permutations of the levels, XᵀX = S·I).
Run of 1 December 2026, `python3 tile_test.py 24 150 1`: 150 admissible splits; ring: 84 splits with a solution,
117,612 arrangements; tile: 30 splits with a solution, 404,352 arrangements; 19 splits with both. Tile design
found and checked: a = [13, 15, −17, 23, 17, −15, −5, −23, 7], b = [−21, 19, 1, 3, −1, 21, −19, −9, −11],
border (−13, 5), (−11, −3), (−9, −13), (−7, 11), (3, 9), (5, −7); positions are numbered 3i + j for the cell (i, j).

## `cube/`

`figure_cube.py` draws Figure 3 of the paper (`figure_cube.png`): the 8 corners of a cube seen along the
direction (1, 2, 4), at the heights −7, −5, …, 7 (Proposition 3 for m = 3). The script checks the eight heights.

## `wheels/`

`figure_wheels.py` draws Figure 4 of the paper (`figure_wheels.png`): the rule of Theorem 3 for 16 runs as weights
on two wheels of seven contrasts each, with the columns u(1) and u(τ). The script checks that the 14 weight
vectors u(g), v(g) are mutually orthogonal and that each uses the weights 1, 2, 4, 8 up to sign.
