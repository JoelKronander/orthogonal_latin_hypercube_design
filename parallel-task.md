# Parallel task: is a ninth column possible with 12 runs?

Give this file to a coding agent, together with `ext2.c`, `check.py`, `designs.txt` and `OLH.lean`. It is independent of the other work on the paper, and it needs more processor cores than the session that found the designs had (2 cores).

## Background (self-contained)

An orthogonal Latin hypercube OLH(n, k) is an n × k integer matrix in which

1. every column is a rearrangement of the n levels
   * n odd: −(n−1)/2, …, (n−1)/2
   * n even: the odd integers −(n−1), −(n−3), …, n−1 (twice the usual half-integer levels)
2. every two different columns have inner product 0.

Known so far: OLH(11, 8), OLH(12, 8), OLH(13, 8) and OLH(15, 8) exist (see `designs.txt`; checked in Lean, see `OLH.lean`). Published tables had 7, 6, 6, 6 columns. Nobody knows whether 9 columns are possible. Exhaustive enumeration in the literature stops at 9 runs (maximum 3, 4, 5 columns for 7, 8, 9 runs).

## The reduction that makes an exhaustive search possible

* Reordering rows changes nothing, so the first column can be fixed as the levels in increasing order. Call it c1.
* Negating a column changes nothing, so keep one of each ± pair of columns.
* Let E be the set of all columns orthogonal to c1 (one per ± pair). Make a graph on E: join two columns when they are orthogonal. An OLH(n, k) is exactly c1 plus a clique of size k−1.
* So "no OLH(n, 9)" is the same as "this graph has no clique of size 8".
* Order E (any fixed total order, e.g. lexicographic). Every clique has a smallest vertex v, and the rest of the clique lies among the neighbours of v that come after v. So for each v, look for a clique of size 7 among its later neighbours. The loop over v is embarrassingly parallel.

`ext2.c` contains a working exact enumerator for "all columns orthogonal to a given base" (meet in the middle over the two halves of the rows) and a clique search. It picks random bases; it is not exhaustive. Read it for the idea, then write the exhaustive version.

## Task A (small, do first): independent replication for 11 runs

Write the exhaustive search from scratch, preferably in a different language from `ext2.c` (Rust, C++ or Julia), and run it for n = 11 (levels −5 … 5). Report:

1. the number of vertices |E|;
2. the number of cliques of size 7 (each is an 8-column design with c1 as first column);
3. whether any clique of size 8 exists (a 9-column design).

The other session is running the same computation with its own program. Do not look at its numbers until yours are final; then compare. Agreement of two independent programs is what makes a computer-search nonexistence result credible in a paper.

Sanity checks before trusting anything: the same program must give maximum 3, 4 and 5 columns for n = 7, 8 and 9, which are the published exhaustive values.

## Task B (the real one): 12 runs

Same computation for n = 12 (levels −11, −9, …, 11).

* Expect about 1.8 million vertices in E, and about 18,000 columns orthogonal to c1 and to a given v (about half of them after v).
* Rough cost: 0.1 s per v with a vectorised pair test, so about 50 core-hours in total. Split the loop over v across all cores, and checkpoint (v index → cliques found) so a crash loses nothing.
* Outcome 1: a clique of size 8 turns up. That is an OLH(12, 9), a new record. Check it with `python3 check.py file.txt`, then add it to `OLH.lean` in the same style as the others and run `lean OLH.lean` (core Lean 4, no Mathlib; Lean 4.24.0 was used).
* Outcome 2: none exists. Report "no OLH(12, 9)" together with |E| and the number of cliques of size 7, so the count can be reproduced by someone else.

## What counts as done

* Task A numbers, produced without seeing the other session's numbers.
* Task B outcome, with the program, the exact command lines, the machine, the wall time, and the checkpoint log.
* A short statement of every symmetry reduction used and why it is safe. A wrong reduction is the most likely way to get a false "none exists".

## If there is time left (stretch)

* 13 runs: not exhaustive (too large), but a long random search for a 9-column design with `ext2 13 2 7 <bases> <seed>` on many cores. One base takes about 5 minutes on one core.
* 15 runs: `ext2 15 3 6 <bases> <seed>` looks for 9 columns; about 40 s per base.

## Paste-ready prompt for the agent

Read parallel-task.md, ext2.c, check.py and designs.txt. Do Task A first: write an exhaustive search from scratch in Rust for orthogonal Latin hypercubes as defined in the file, validate it on n = 7, 8, 9 (maximum 3, 4, 5 columns), then run n = 11 and report |E|, the number of 7-cliques and whether an 8-clique exists. Then do Task B for n = 12 using every core, with checkpointing. State every symmetry reduction you use and justify it. If you find a 9-column design, verify it with check.py and add it to OLH.lean. Do not claim a nonexistence result unless the run completed over every vertex and the log shows it.
