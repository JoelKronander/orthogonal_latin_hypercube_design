"""Checks one design file against the definition of an orthogonal Latin hypercube.

    python3 check_olh.py olh52_50.txt

The file holds one run per line, as integers in the integer scaling of the paper: the levels of a design
with n runs are -(n-1), -(n-3), ..., n-1.  The script needs Python 3 only and uses exact integer
arithmetic.  check_designs.py checks every design of this folder, and more; this script is the short
version for a reader who wants to check a single file.
"""
import sys

rows = [[int(v) for v in line.split()] for line in open(sys.argv[1]) if line.strip()]
n, k = len(rows), len(rows[0])
assert all(len(r) == k for r in rows), "the rows have different lengths"
cols = list(zip(*rows))
levels = list(range(-(n - 1), n, 2))
latin = all(sorted(c) == levels for c in cols)
bad = [(i, j) for i in range(k) for j in range(i + 1, k) if sum(x * y for x, y in zip(cols[i], cols[j])) != 0]
print(f"{n} runs, {k} columns")
print(f"every column is a permutation of the levels {levels[0]}, {levels[1]}, ..., {levels[-1]}: {latin}")
print(f"pairs of columns whose inner product is not zero: {len(bad)} of {k * (k - 1) // 2}")
sys.exit(0 if latin and not bad else 1)
