#!/usr/bin/env python3
"""Summarise the ext2 logs of the 13-run, 9-column random search.

usage: python3 n13-9col-summary.py [DIR]

Reads DIR/n13-9col.seed<seed>.log (default DIR: the directory of this script), writes
DIR/n13-9col.bases.tsv with one line per completed base, and prints one line per seed.
"""
import glob
import os
import re
import sys

d = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
line_re = re.compile(
    r"^base (\d+): (\d+) extension columns, (\d+) orthogonal pairs, (\d+) cliques of size (\d+)\s+\[(\d+)s\]$"
)

rows = []
found = []
other = []
for path in glob.glob(os.path.join(d, "n13-9col.seed*.log")):
    seed = int(re.search(r"seed(\d+)\.log$", path).group(1))
    for line in open(path):
        line = line.rstrip("\n")
        m = line_re.match(line)
        if m:
            base, cols, pairs, cliques, size, secs = map(int, m.groups())
            assert size == 7
            rows.append((seed, base, cols, pairs, cliques, secs))
        elif "FOUND" in line:
            found.append((seed, line))
        elif line.strip():
            other.append((seed, line))
rows.sort()

with open(os.path.join(d, "n13-9col.bases.tsv"), "w") as f:
    f.write("seed\tbase\textension_columns\torthogonal_pairs\tcliques_of_size_7\tcpu_seconds_since_process_start\n")
    for r in rows:
        f.write("\t".join(map(str, r)) + "\n")

print("| seed | bases completed | extension columns (min-max) | orthogonal pairs (min-max) | cliques of size 7 | CPU seconds at last completed base |")
print("|---|---|---|---|---|---|")
for seed in sorted({r[0] for r in rows}):
    rs = [r for r in rows if r[0] == seed]
    assert [r[1] for r in rs] == list(range(1, len(rs) + 1)), seed
    print(
        f"| {seed} | {len(rs)} | {min(r[2] for r in rs):,}-{max(r[2] for r in rs):,} | "
        f"{min(r[3] for r in rs):,}-{max(r[3] for r in rs):,} | {sum(r[4] for r in rs)} | {rs[-1][5]:,} |"
    )
print()
print(f"seeds: {len({r[0] for r in rows})}; bases completed: {len(rows)}")
print(f"extension columns per base: {min(r[2] for r in rows):,} to {max(r[2] for r in rows):,}")
print(f"orthogonal pairs per base: {min(r[3] for r in rows):,} to {max(r[3] for r in rows):,}")
print(f"cliques of size 7 over all bases: {sum(r[4] for r in rows)}")
print(f"FOUND lines: {len(found)}; other non-empty lines: {len(other)}")
for seed, line in found + other:
    print(f"  seed {seed}: {line}")
