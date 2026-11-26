# Results of the exhaustive searches

Program: `../olh-search` (Rust). Definitions and the justification of every symmetry reduction
are in `../olh-search/README.md`.

## Summary

| runs n | columns orthogonal to c1, `\|E\|` | cliques of size 7 (8-column designs, c1 first) | cliques of size 8 (9 columns) | 8-column designs up to equivalence | maximum columns |
|---|---|---|---|---|---|
| 7 | 92 | – | – | – | 3 |
| 8 | 468 | – | – | – | 4 |
| 9 | 3,344 | – | – | – | 5 |
| 11 | 210,240 | 912 | **0** | 57 | **8** |
| 12 | 2,149,332 | 688 | **0** | 44 | **8** |

"Up to equivalence" means up to row order, column order and column signs.

**There is no OLH(11, 9) and no OLH(12, 9).** Both runs completed over every starting vertex;
the logs below show it.

The 12-run result comes from the reduced search (`--mode d4`, four reductions). An unreduced
12-run search (`--mode full`, the three reductions of `parallel-task.md` only) is recorded
separately at the end of this file.

## Machine

4 virtual CPUs (KVM guest) of an Intel Xeon, family 6 model 207, 2.10 GHz, with AVX-512;
15 GB RAM; Linux 6.18.44; rustc 1.97.0. No other machine was used.

## 11 runs

```bash
../olh-search/target/release/olh-search 11 --mode full --save-size 7 --checkpoint n11-full.log --design-out n11-design.txt
```

Wall time 40 s (158 CPU-seconds), 822 of 822 blocks, 215,190,633,376 inner-product tests.

| clique size | columns | number of cliques |
|---|---|---|
| 1 | 2 | 210,240 |
| 2 | 3 | 235,638,430 |
| 3 | 4 | 1,955,156,104 |
| 4 | 5 | 216,706,730 |
| 5 | 6 | 6,359,092 |
| 6 | 7 | 118,720 |
| 7 | 8 | 912 |
| 8 | 9 | 0 |

The same numbers come out of:

* the scalar kernel (`--scalar`, 334 s, `n11-full-scalar.txt`): identical counts and an
  identical number of inner-product tests;
* the reduced search (`--mode d4 --expand-from 5 --save-size 7 --checkpoint n11-d4.log`, 25 s):
  52,654 starting vertices, 241 cliques of size 7 found, reconstructed totals
  6,359,092 / 118,720 / 912 for sizes 5, 6, 7.

## 12 runs

```bash
./bin/olh-search-v1 12 --mode d4 --block 128 --expand-from 6 --save-size 7 --checkpoint n12-d4.log --time-limit 6600
```

`bin/olh-search-v1` is the release build of `../olh-search/src/main.rs` at commit `d4434ec`
(a rebuild from that commit was compared byte for byte with the running binary).

* Started 2026-11-26 18:48:00 UTC, finished 20:15 UTC, in a single run (no resume was needed).
* Search wall time 5,230 s (87 min); 20,919 CPU-seconds summed over the blocks (5.8 core-hours).
  The wall time is an upper bound: the process was paused for about 80 s and shared the machine
  with short test runs for a few minutes.
* 4,201 of 4,201 blocks; 537,614 of 537,614 starting vertices; 39,637,532,364,575
  inner-product tests.
* Program output: `n12-d4.run1.stdout.txt`. Progress lines: `n12-d4.run1.progress.txt`.
* Checkpoint log: `n12-d4.log`, one `B` line per block (block number, starting vertices in the
  block, tests, largest candidate set, largest second-level set, seconds, then the clique counts
  for sizes 1..16 and the orbit weights for sizes 1..16 in units of 1/720720).

| clique size | columns | found by the reduced search | all cliques (reconstructed) |
|---|---|---|---|
| 1 | 2 | 537,614 | 2,149,332 |
| 2 | 3 | 4,960,556,627 | |
| 3 | 4 | 231,668,584,258 | |
| 4 | 5 | 48,889,158,579 | |
| 5 | 6 | 59,883,533 | |
| 6 | 7 | 79,979 | 303,030 |
| 7 | 8 | 190 | 688 |
| 8 | 9 | 0 | 0 |

The 190 designs found are in `n12-d4.designs.txt` (c1 first, 12 rows each).

## Independent checks of the saved designs

`verify_designs.py` is plain Python and shares no code with the search program. It uses
`../check.py` for the validity test.

```bash
python3 verify_designs.py n12-d4.designs.txt
```

```bash
python3 verify_designs.py n11-d4.designs.txt n11-full.designs.txt
```

Output:

* 12 runs: all 190 designs pass `check.py`; their "c1 first" forms number 688, the same as the
  reconstructed count; they fall into 44 classes; the OLH(12, 8) of `../OLH.lean` is among them.
* 11 runs: all 241 designs pass; their forms number 912 and are **exactly** the 912 designs of
  the unreduced search; 57 classes; the OLH(11, 8) of `../OLH.lean` is among them.

The second point is the direct test of the fourth reduction: on 11 runs the reduced search plus
orbit reconstruction gives the same set of designs as the search without it.

## Auditing a checkpoint log

A run is complete when the header's `roots` is covered: every block number from 0 to
`ceil(roots / block) - 1` appears exactly once and the per-block root counts add up to `roots`.
For `n12-d4.log`: 4,201 block lines, numbers 0..4200 each once, no malformed line, root counts
add up to 537,614, size-8 count 0 in every line.

## Unreduced 12-run search

`n12-full.log` is the checkpoint of the same search with `--mode full`, i.e. without the fourth
reduction. It needs about four times the work of the reduced run.

```bash
./bin/olh-search-v1b 12 --mode full --block 512 --save-size 7 --checkpoint n12-full.log --time-limit 6300
```

Status: **in progress** (started 2026-11-26 20:22 UTC; rerunning the same command resumes).
After the first chunk (105 min): 510 of 4,198 blocks, about a third of the inner-product tests,
437 cliques of size 7 and none of size 8 so far.
Expected if the reduced search is right: 688 cliques of size 7, 303,030 of size 6, none of
size 8. Until its last block is logged, the 12-run statement above rests on the reduced search.
