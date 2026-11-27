# olh-search: exhaustive search for orthogonal Latin hypercubes

Written from scratch in Rust (standard library only) for the task in `../parallel-task.md`.
It shares no code with `../ext2.c`.

## What it computes

For `n` runs, with the levels of `parallel-task.md`:

* `c1` is the column of levels in increasing order.
* `E` is the set of rearrangements of the levels orthogonal to `c1`, one per ± pair
  (the representative is the one whose first non-zero entry is negative), in lexicographic order.
* Two columns of `E` are joined when their inner product is 0.
* A clique of size `s` in this graph, together with `c1`, is an OLH(n, s+1).

The program enumerates `E` by plain depth-first search over all rearrangements (no pruning other
than the sign rule), then enumerates **every** clique and counts them by size.

## Build and run

```bash
cargo build --release
```

```bash
./target/release/olh-search 11 --mode full
```

```bash
./target/release/olh-search 12 --mode d4 --block 128 --expand-from 6 --save-size 7 --checkpoint n12-d4.log --time-limit 6600
```

Options: `--mode full|d4`, `--threads T`, `--block B` (roots per checkpoint block),
`--checkpoint FILE` (one line per finished block; a rerun with the same file resumes),
`--time-limit SECS` (stop taking new blocks), `--sample S` (only every S-th block, for timing;
never reports completion), `--scalar` (reference kernel instead of AVX-512), `--save-size K`
(write every clique of size ≥ K to `FILE.cliques`), `--expand-from K` (d4 mode: sizes for which
the full count is reconstructed), `--design-out FILE` (write one largest saved design as rows).
`olh-search <n> --dump-cliques FILE.cliques OUT.txt` does no search; it writes the saved cliques
as explicit designs.

The run ends with `COMPLETE` only if every block was searched; otherwise it prints `INCOMPLETE`
and draws no conclusion.

## Every reduction used, and why it is safe

1. **Row order.** Permuting the rows of a design changes no inner product and keeps every column
   a rearrangement of the levels. A column has `n` distinct entries, so there is exactly one row
   order in which a chosen column is increasing. Hence every OLH is equivalent to one whose first
   column is `c1`.

2. **Column sign.** `(-v)·w = -(v·w)`, and `-v` is a rearrangement of the levels because the
   levels are symmetric about 0. So `v` and `-v` have the same neighbours, they cannot both be in
   a design (`v·(-v) ≠ 0`), and replacing a column by its representative keeps the design a
   design. One vertex per ± pair loses nothing.

3. **Smallest vertex first.** `E` is totally ordered. Every clique has a unique smallest vertex
   `v`, and the rest of the clique lies among the neighbours of `v` that come after `v`. So each
   clique is found exactly once, from its smallest vertex. This is the whole of `--mode full`.

4. **Pair symmetry (`--mode d4` only).** Take a design `D` with columns `d_1 … d_k`. For an
   ordered pair of different columns `(a, b)` and a sign `s`, sort the rows so that `s·d_a` is
   increasing and read off `d_b`; call the ± class of the result `f(a, b, s)`. It is a vertex of
   `E`. Choose `(a*, b*, s*)` so that `f` is smallest in the order of `E`, and call that vertex
   `v`. Now sort the rows of `D` by `s*·d_a*`. The first column is `c1`, and the other columns are
   the vertices `f(a*, c, s*)` for `c ≠ a*`, which form a clique `K`. Then:

   * `v` is the smallest vertex of `K`, because every member of `K` is a value of `f`;
   * the images of `v` under "reverse the rows" and "swap the two columns" are
     `f(a*, b*, -s*)` and `f(b*, a*, ±)`, also values of `f`, so none is smaller than `v`;
   * the same holds for every other member `w` of `K`: its images are `f(a*, c, -s*)` and
     `f(c, a*, ±)`, so none is smaller than `v`.

   So every design is equivalent to one that is found by a search which (i) starts only from
   vertices `v` that are the smallest of their four images, and (ii) keeps only candidates `w`
   all of whose four images are ≥ `v`. That is exactly what `--mode d4` does. It decides
   existence correctly; it sees roughly a quarter of the cliques.

   The program does not rely on this argument alone. For every clique it finds of size
   ≥ `--expand-from`, it builds all "`c1` first" forms of the design (each column, each sign,
   re-sorted), counts how many of those forms the reduced search finds, and adds
   (number of forms)/(number found) to a running total. If the argument above is right, this
   total is the number of cliques in the full graph. It is compared with `--mode full` below.

Nothing else is pruned. In particular there is no bound-based pruning: the clique search visits
every clique of every size. (The only shortcut is that a second-level set with fewer than three
orthogonal pairs is not searched for cliques of size ≥ 5, which cannot exist there.)

## The orthogonality test

Rows are stored in pairs as bytes. One side is shifted to be non-negative (legal because every
column sums to 0, so the shift adds 0 to the inner product), and `vpmaddubsw` gives 32 inner
products per instruction group. No value can saturate: the largest pair sum for `n ≤ 16` is 900.
The vector kernel is compared with a scalar reference on random inputs at every start-up, the
whole search can be run with `--scalar`, and every saved clique is re-checked with plain integer
arithmetic before it is written.

## Checks

| check | result |
|---|---|
| n = 7, 8, 9: maximum columns | 3, 4, 5 (the published exhaustive values) |
| n = 7, 8, 9: `|E|` and clique counts of every size vs `crosscheck.py` (naive Python, no symmetry beyond ± and row order) | identical |
| n = 7, 8, 9, 11: AVX-512 kernel vs `--scalar` (full mode) | identical counts and identical number of tests |
| n = 7, 8, 9: d4 reconstructed counts vs full counts, every size | identical |
| n = 11: d4 reconstructed counts vs full counts, sizes 5, 6, 7 | identical (6,359,092 / 118,720 / 912) |
| n = 12: d4 reconstructed counts vs full counts, sizes 6, 7; and the two sets of 8-column designs | identical (303,030 / 688; same 688 designs) |
| n = 10 | `|E| = 0`, as it must be: no two orthogonal columns exist when n ≡ 2 (mod 4) |
| n = 11: designs of the reduced search, expanded by `../runs/verify_designs.py` (plain Python) | exactly the 912 designs of the full search |
| n = 11, 12: every saved 8-column design | passes `../check.py` |
| n = 11, 12: the designs of `../OLH.lean` | found by the reduced search |

## Results

See `../runs/README.md` for the numbers, command lines, machine and logs.
