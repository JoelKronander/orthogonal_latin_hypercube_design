# Programs

The programs that found or checked the designs, as they were run. Python 3 with NumPy; the C programs
state their compile command in their first lines. None of them is needed to check a design: the Lean
files in `../lean` and `../designs/check_designs.py` do that.

## `two_circulant/` (Section 4.1)

| File | What it does |
|---|---|
| `tcb.py` | Two circulant blocks with a border: lists the admissible splits of the levels and meets in the middle between the two sequences. `python3 tcb.py 16 7` finds a design with 16 runs and 14 columns at once. |
| `sieve.c` | The search that found the designs with 40 runs and 38 columns: meet in the middle, cut into residue classes modulo 9. |
| `brute.c` | Reference count for `sieve.c` at 16 and 28 runs. |
| `sieve3.c` | The same search with finer classes (residues modulo 27) and a spectral test, written for 52 runs and 50 columns; found `designs/olh52_50.txt` on a 4-VM GCP Spot fleet (384 vCPUs, 7.8 hours). Tested against `sieve.c`: at 28 runs it gives the same complete solution lists for two splits (264 and 126 solutions, every class searched); at 40 runs it gives the same number of arrangements in a class and finds each of the four designs `designs/olh40_38*.txt` again in its class. Built with `-DCHECK` it tests every arrangement against the definition, and every arrangement that the spectral test drops against the bound in double precision. Measured on two cloud cores at 52 runs: 2.1 core-seconds for a class of 4.2·10⁸ arrangements (2·10⁸ per core-second), 0.75 GB per thread; the header of the file has the method and the options. |
| `gauss_rrr.c` | Gaussian-integer $\pi_{n+1}$-factored RRR solver for Proposition 1 whenever $p = n + 1 \equiv 1 \pmod 4$ is prime ($n = 16, 28, 40, 52, 88, \dots$). Enforcing $b_t \equiv I a_t \pmod p$ ($I^2 \equiv -1 \pmod p$) writes $a_t + i b_t = (1 + i)\pi (u_t + i v_t)$ with tiny coordinates $O(\sqrt{n})$, forces every PAF residual to be divisible by $4(n+1)$ (and by $8(n+1)$ automatically when $q \equiv 3 \pmod 4$ via parity-aligned quad rotations, cutting constraint volume by $10^{15.3}\times$ at $n=40$, $10^{19.0}\times$ at $n=52$, and $10^{45.0}\times$ at $n=88$), and runs Elser's RRR with a fused warm-started $O(q^2)$ Hungarian 2D assignment projection and exact 1-swap polish (`-p` adds Paley($q$) mod-4 locking when $q \equiv 3 \pmod 4$ is prime). Verified end-to-end with `check_solution.py`: solves $n = 16$ in $<0.001\text{s}$, $n = 28$ in $\sim 0.02\text{s}$, and $n = 40$ in `0.5–9s` (median `3.0s`, 5/5 seeds on 18 laptop cores at `~16M it/s`); at $n = 52$ runs at `~10M it/s` (reaches `L1_uv = 8` in 5 min / $3\times 10^9$ iters). |
| `class_of.py` | The class of `sieve3.c` that holds a given solution or design; used for the test just described. |
| `run_ec2.sh`, `gcp_fleet.sh`, `RUN_52.md` | Runs the search of `sieve3.c` for 52 runs so that it survives being stopped (GCP Spot VMs, AWS EC2 Spot Instances, or any Linux machine), automates a multi-VM GCP Spot fleet, and documents how to replicate the experiment. Tested live on GCP (`n2-highcpu-96` Spot fleet) and AWS (`c8a.4xlarge` benchmark). |
| `check_solution.py` | Exact check of the solutions that `sieve.c` prints; writes the design files. |
| `gen_lean.py` | Writes the Lean file for a design with 40 runs (`OLH40.lean`). |
| `circm.c` | The cyclic designs (no longer in the paper, see `removed_from_paper.md`): exact search with a cyclic group acting on the columns. |
| `gen_many.py` | Writes `OLH_many.lean` from `../../designs/all_designs.json`. |
| `gen_prop2_examples.py` | Writes `lean/mathlib/OLH_prop2_examples.lean` and `OLH_prop2_40.lean`: each design from two circulant blocks is the design of Proposition 1 for its sequences. `python3 gen_prop2_examples.py ../../lean ../../lean/mathlib`. |

## `four_circulant/` (Section 4.1, Appendix A)

| File | What it does |
|---|---|
| `border.py`, `border8.py` | Borders with four and with eight rows. |
| `border6.py`, `enum6all.py`, `enum6v.py` | Borders with six rows: the search that finds none for n ≡ 3 (mod 4), 19 ≤ n ≤ 63. |
| `enum7.py`, `enum7s.py`, `enumf.py` | Borders with seven rows (and with any odd number of rows) when the level 0 lies inside a sequence. |
| `comp11.py` | The border with eleven rows for 59 runs. |
| `fc.c`, `mitm.c`, `small.py` | Searches for the four sequences once the border is fixed (`mitm.c`: meet in the middle; `small.py`: block order at most 5). |
| `fc2.py`, `fc_build.py`, `run7.py`, `run11.py` | Drivers: border → sequences → design → check. `run7.py` and `run11.py` expect `mitm` compiled next to them (`cc -O3 -o mitm mitm.c`). The search for the sequences is randomised: whether a run finds a design depends on the seeds and on the parameters L, m1 and trials. `python3 enum7.py 27; python3 run7.py 27` finds a design with 27 runs and 20 columns at once. |
| `gen_fc_lean.py` | Writes the Lean files `FC<n>*.lean` for one design. |
| `gen_prop5_examples.py` | Writes `lean/mathlib/OLH_prop5_examples.lean`: each of the 29 designs is the design of Proposition 2 for its sequences and border. `python3 gen_prop5_examples.py ../../designs/designs_fc.json ../../lean/mathlib`. |

## `rule/` (Section 4.2)

| File | What it does |
|---|---|
| `rule.py` | The rule of Theorem 3 (a). `python3 rule.py 4` and `python3 rule.py 8` build and check the designs with 16 and 256 runs (`rule16.npy`, `rule256.npy`); `python3 rule.py 16` checks orthogonality for 65536 runs without building the design. |
| `cyc.py` | The same rule in the cyclic form that the Lean proof uses. |
| `rule_plus.py` | Theorem 3 (b), with the doubling step in the form of contrasts (one more factor at each step): n = 2^(2^k + t) runs and n − 2^(t+1) columns, built definition by definition as in `lean/RulePlus.lean`. `python3 rule_plus.py 2 1` builds and checks 32 runs and 28 columns, `2 3` 128 and 112, `3 1` 512 and 508, `3 2` 1024 and 1016; a third argument names a file for the design. |
| `cito.py` | The complex variant for other powers of two. `python3 cito.py 6 3000` finds the design with 64 runs and 60 columns. |
| `doubling_rule.py` | The start of the doubling step in the notation of Section 4.2: builds X, Y, S and T as in the proof of Theorem 3 (b) for 16 and 256 runs, applies the steps (to 128 and to 512 runs) and checks the hypotheses of Proposition 4 at every step, and also the classes of runs and the two distances of Section 4.4. |
| `doubling.py` | Proposition 4, the doubling step as a statement about matrices (`lean/Doubling.lean`): checks the hypotheses and the new design at every step, starting from two runs (up to 64 runs and 32 columns) and from the rule with 16 and 256 runs (`lean/DoublingRule.lean`). |
| `pow2_variants.py` | Computations only, no proof and not in Lean: weighted complementary sequences in 4 × 4 and 8 × 8 arrangements, with shifts found at random. They give 60 columns for 64 runs and 120 for 128 runs, where the rule with more factors (`rule_plus.py`) gives 56 and 112; with the argument `big` also 4092 columns for 4096 runs, and the two conditions (no design is built) for 2^17 and 2^24 runs with n − 4 columns. |
| `sanity256.py` | The checks of the 256-run design quoted in Section 4.2 (run `rule.py 8` first). |
| `blocks.py` | The proof of Theorem 3 (a) in the paper: the coefficient matrix of the rule is the array of Proposition 1 without a border, with circulant blocks A = p(T⁻¹) and B = M_(1/γ) q(T⁻¹), and AAᵀ + BBᵀ is (4^m − 1)/3 times the identity. `python3 blocks.py 4` and `python3 blocks.py 8` check it for 16 and 256 runs. |
| `gen_rule_lean.py` | Writes the Lean files `R<n>*.lean` for a design. |

## `distances/` (Section 4.4)

| File | What it does |
|---|---|
| `distances.py` | The smallest squared distance between two runs of every design of `../designs`, against the bound 2kS/n of Theorem 5; lists the designs that attain it and their classes of runs. |
| `jung.py` | The steps of the proof of Theorem 5 in the paper (projection onto the space orthogonal to the columns and the all-ones vector, the bound that Jung's theorem gives, the case of equality), checked with exact arithmetic on every design of `../designs` with at most n − 2 columns: 170 designs, 17 of which attain the bound. Jung's theorem itself is not checked. |
| `gen_dist4_lean.py` | Writes the Lean files of `../lean/dist` (the designs with n − 4 columns for 32, 40, 56 and 64 runs). |
| `gen_groups256_lean.py` | Writes `../lean/r256/R256_groups.lean` (the two classes of runs of the design with 256 runs). |

## Other folders

| File | What it does |
|---|---|
| `products/gen_prod.py` | Builds eight product designs of Lemma 2 (Appendix D) and checks them with integer arithmetic. The Lean files that it used to write were removed: Lemma 2 is proved in general (`lean/OLH_product.lean`, `lean/mathlib/OLH_multiples.lean`). |
| `growth/couple.py` | The coupling of Lin, Mukerjee and Tang (2009) with the designs of the repository as base (`lean/mathlib/OLH_couple.lean`): builds the designs with 121, 256, 289, 361, 529, 625, 729 and 841 runs and 96, 224, 216, 280, 432, 468, 616 and 780 columns and checks them with exact integer arithmetic. `python3 couple.py 11 out.txt` writes one of them. |
| `growth/cube_lemma_check.py` | Builds and checks the designs with q^d runs of the general cube lemma (no longer in the paper, see `removed_from_paper.md`) in eight cases, and the designs of Lemma 4 in three. |
| `upper_bounds/appC_check.py`, `thm2.py` | Numerical check of the reductions of Appendix B and of Theorem 1 (b). |
| `upper_bounds/butler_check.py` | The Latin hypercubes of Butler (2001) for prime n, in the form given by Wang, Xiao and Mandal (arXiv:2010.09154): for every prime from 7 to 61 their columns are correlated, with correlations up to 0.11 (Section 1.2). They are orthogonal for a trigonometric model, not in the sense of the paper. |
| `exhaustive/README.md` | The exhaustive searches for 11 and 12 runs (no design with 9 columns). They are outside the paper, which proves 8 ≤ k\* ≤ 9 for both run sizes. |
| `exhaustive/exh.c` | The C program of these searches: exhaustive search over all columns orthogonal to a first column. |
| `exhaustive/classes2.py` | Counts the classes of designs with two columns by brute force over all orders of the second column: 23, 125 and 845 for 7, 8 and 9 runs (the controls of the searches). |
| `exhaustive/exh_ord.c`, `listcheck.py` | Cross-checks of a second, independent search program in its own vertex order, and of its list of designs. That program (Rust) and its logs are no longer in the repository; they are in its history up to commit 43dee8f. |
