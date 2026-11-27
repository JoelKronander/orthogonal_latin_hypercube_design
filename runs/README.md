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

For 12 runs the search was done twice: reduced (`--mode d4`, four reductions, 87 min) and
unreduced (`--mode full`, only the three reductions of `parallel-task.md`, 5.25 h). The two agree
on every number they share and on the set of 8-column designs.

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

## 12 runs, reduced search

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

| clique size | columns | found by the reduced search | all cliques, reconstructed from it | all cliques, counted by the unreduced search |
|---|---|---|---|---|
| 1 | 2 | 537,614 | | 2,149,332 |
| 2 | 3 | 4,960,556,627 | | 19,624,997,428 |
| 3 | 4 | 231,668,584,258 | | 905,702,096,016 |
| 4 | 5 | 48,889,158,579 | | 188,994,927,100 |
| 5 | 6 | 59,883,533 | | 229,013,234 |
| 6 | 7 | 79,979 | 303,030 | 303,030 |
| 7 | 8 | 190 | 688 | 688 |
| 8 | 9 | 0 | 0 | 0 |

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
  reconstructed count, and (second command of the last section) are **exactly** the 688 designs
  of the unreduced search; they fall into 44 classes; the OLH(12, 8) of `../OLH.lean` is among
  them.
* 11 runs: all 241 designs pass; their forms number 912 and are **exactly** the 912 designs of
  the unreduced search; 57 classes; the OLH(11, 8) of `../OLH.lean` is among them.

The second point is the direct test of the fourth reduction: on 11 runs the reduced search plus
orbit reconstruction gives the same set of designs as the search without it.

## Auditing a checkpoint log

A run is complete when the header's `roots` is covered: every block number from 0 to
`ceil(roots / block) - 1` appears exactly once and the per-block root counts add up to `roots`.
For `n12-d4.log`: 4,201 block lines, numbers 0..4200 each once, no malformed line, root counts
add up to 537,614, size-8 count 0 in every line.

## 12 runs, unreduced search

The same search with `--mode full`, i.e. without the fourth reduction: every one of the
2,149,332 vertices is a starting vertex.

```bash
./bin/olh-search-v1b 12 --mode full --block 512 --save-size 7 --checkpoint n12-full.log --time-limit 6300
```

`bin/olh-search-v1b` is the release build of `../olh-search/src/main.rs` at commit `df40451`;
its search code is the same as at `d4434ec` (the commit only adds the `--dump-cliques` mode).

* Three consecutive invocations of that command, each stopping itself after 105 min and the next
  one resuming from the checkpoint: 2026-11-26 20:22:53 to 22:08:13 UTC (blocks done: 510),
  22:08:28 to 23:53:58 UTC (1,217), 23:54:04 to 2026-11-27 01:38:29 UTC (4,198).
* Search wall time 6,317 + 6,326 + 6,262 = 18,905 s (5.25 h); 75,558 CPU-seconds summed over the
  blocks (21.0 core-hours).
* 4,198 of 4,198 blocks; 2,149,332 of 2,149,332 starting vertices; 155,846,272,292,176
  inner-product tests.
* Output of the last invocation: `n12-full.run3.stdout.txt`. Progress lines:
  `n12-full.run1.err`, `n12-full.run2.err`, `n12-full.run3.err`. Checkpoint log: `n12-full.log`
  (4,198 block lines, numbers 0..4197 each once, no malformed line, root counts add up to
  2,149,332, size-8 count 0 in every line).
* The clique counts are in the last column of the table above: 688 of size 7, none of size 8.
* The 688 designs are in `n12-full.designs.txt`.

```bash
python3 verify_designs.py n12-d4.designs.txt n12-full.designs.txt
```

reports that the 190 designs of the reduced search expand to exactly the 688 designs of the
unreduced search. So the non-existence of an OLH(12, 9) does not depend on the fourth reduction.

## 13 runs, 9 columns: random search with ext2 (not exhaustive)

This is a different kind of run from the ones above. `../ext2.c` picks a random pair of
orthogonal base columns (the first is c1), lists every column orthogonal to both, and looks for
7 of them that are pairwise orthogonal. Finding one gives an OLH(13, 9).

**Outcome: nothing found.** 378 bases were completed in 10 hours on 4 cores, and ext2 reported
no set of 7 pairwise orthogonal extension columns for any of them.

**This proves nothing about whether an OLH(13, 9) exists.** Only 378 random choices of the second
column were tried. It is not an exhaustive search and gives no bound of any kind.

### Commands

```bash
gcc -O3 -mavx2 -o runs/bin/ext2 ext2.c
```

Each process is

```bash
./ext2 13 2 7 100000 <seed>
```

and the processes were started four at a time, one per core, by `n13-9col.sh`, which stops all
of them as soon as one prints `FOUND` or when its time limit is reached:

```bash
bash runs/n13-9col.sh "$PWD/runs/bin/ext2" /home/user/olh-live/n13 36000 101 102 103 104
```

```bash
bash runs/n13-9col.sh "$PWD/runs/bin/ext2" /home/user/olh-live/n13 6900 105 106 107 108
```

```bash
bash runs/n13-9col.sh "$PWD/runs/bin/ext2" /home/user/olh-live/n13 6900 109 110 111 112
```

```bash
bash runs/n13-9col.sh "$PWD/runs/bin/ext2" /home/user/olh-live/n13 6900 113 114 115 116
```

```bash
bash runs/n13-9col.sh "$PWD/runs/bin/ext2" /home/user/olh-live/n13 6900 117 118 119 120
```

```bash
bash runs/n13-9col.sh "$PWD/runs/bin/ext2" /home/user/olh-live/n13 985 121 122 123 124
```

The logs were written outside the repository while the processes ran and copied here unchanged
afterwards.

### Machine

The machine described above (4 virtual CPUs, Intel Xeon 2.10 GHz, 15 GB RAM), gcc 13.3.0.
Each process used about 330 MB; about 15 GB was free before each start.

### Timings

All times are 2026-11-27, UTC.

| chunk | seeds | start | end | search time | bases completed per seed | found |
|---|---|---|---|---|---|---|
| 1 | 101-104 | 04:23:08 | about 06:26:10 | about 7,382 s | 21, 21, 21, 21 | nothing |
| 2 | 105-108 | 08:26:16 | 10:21:16 | 6,900 s | 17, 17, 18, 18 | nothing |
| 3 | 109-112 | 10:21:48 | 12:16:57 | 6,909 s | 18, 18, 18, 18 | nothing |
| 4 | 113-116 | 12:17:11 | 14:12:20 | 6,909 s | 18, 18, 18, 18 | nothing |
| 5 | 117-120 | 14:12:37 | 16:07:46 | 6,909 s | 18, 18, 18, 18 | nothing |
| 6 | 121-124 | 16:08:00 | 16:24:32 | 992 s | 2, 2, 2, 2 | nothing |
| total | 24 seeds | | | 36,001 s (10.0 h) | 378 bases | nothing |

* Search wall time 36,001 s (10.0 h) with four processes, i.e. 40.0 core-hours. One base took
  about 6 minutes of one core.
* The first invocation was meant to run the whole 10 hours, but the machine was suspended at
  about 06:26 UTC, which killed the four processes. Its end time is the time of the last log
  line; no later output exists. Nothing ran between 06:26 and 08:26 UTC. From 08:26 the search
  was run in chunks of at most 6,900 s, each with four new seeds, so that no base is repeated.
  The clock time from first start to last end is 12 h 1 min.
* The base each process was working on when it was stopped is not counted and has no log line
  (24 unfinished bases in all).
* Start and end lines of the driver: `n13-9col.status.txt`.

### Per seed and per base

`n13-9col.seed<seed>.log` holds the output of one process, one line per completed base, exactly
as ext2 printed it: the number of extension columns listed, the number of orthogonal pairs among
them, the number of sets of 7 pairwise orthogonal ones, and the CPU seconds since the process
started. The same 378 lines are collected in `n13-9col.bases.tsv`.

```bash
python3 runs/n13-9col-summary.py
```

writes that table and prints:

| seed | bases completed | extension columns (min-max) | orthogonal pairs (min-max) | cliques of size 7 | CPU seconds at last completed base |
|---|---|---|---|---|---|
| 101 | 21 | 151,089-168,589 | 73,928,272-92,898,935 | 0 | 7,300 |
| 102 | 21 | 151,824-157,462 | 74,977,583-80,485,555 | 0 | 7,214 |
| 103 | 21 | 150,590-157,100 | 73,265,272-80,300,654 | 0 | 7,195 |
| 104 | 21 | 149,492-158,644 | 72,591,463-82,261,320 | 0 | 7,180 |
| 105 | 17 | 151,517-165,538 | 74,498,045-89,446,831 | 0 | 6,438 |
| 106 | 17 | 153,111-164,744 | 76,097,053-88,415,666 | 0 | 6,439 |
| 107 | 18 | 151,339-159,998 | 74,311,590-82,886,953 | 0 | 6,657 |
| 108 | 18 | 149,217-156,837 | 71,694,487-79,978,707 | 0 | 6,515 |
| 109 | 18 | 151,017-157,492 | 73,932,563-80,845,385 | 0 | 6,475 |
| 110 | 18 | 150,814-157,548 | 73,778,228-80,957,424 | 0 | 6,599 |
| 111 | 18 | 150,829-164,418 | 73,490,906-87,991,307 | 0 | 6,720 |
| 112 | 18 | 150,898-159,651 | 73,857,859-82,867,406 | 0 | 6,629 |
| 113 | 18 | 151,781-159,585 | 74,490,079-82,905,233 | 0 | 6,798 |
| 114 | 18 | 148,689-158,009 | 71,455,523-81,157,163 | 0 | 6,598 |
| 115 | 18 | 152,565-159,943 | 75,701,251-83,170,259 | 0 | 6,804 |
| 116 | 18 | 151,177-157,370 | 73,932,970-80,814,526 | 0 | 6,664 |
| 117 | 18 | 151,780-158,804 | 74,743,197-82,131,290 | 0 | 6,822 |
| 118 | 18 | 149,793-157,306 | 72,647,475-80,998,183 | 0 | 6,573 |
| 119 | 18 | 150,552-161,106 | 73,474,198-84,597,406 | 0 | 6,579 |
| 120 | 18 | 149,949-157,167 | 72,994,821-80,703,383 | 0 | 6,685 |
| 121 | 2 | 151,929-155,347 | 75,061,696-78,415,146 | 0 | 732 |
| 122 | 2 | 154,164-156,584 | 76,717,926-79,574,916 | 0 | 754 |
| 123 | 2 | 155,940-156,275 | 78,789,714-79,473,926 | 0 | 769 |
| 124 | 2 | 153,684-153,822 | 76,530,190-76,978,852 | 0 | 737 |

Over all 378 bases: 148,689 to 168,589 extension columns and 71,455,523 to 92,898,935
orthogonal pairs per base; 0 sets of 7 pairwise orthogonal columns; no `FOUND` line and no other
output in any log.

No design file was written and `../OLH.lean` is unchanged.
