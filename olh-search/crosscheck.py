"""Naive brute-force cross-check of olh-search for small n (no symmetry beyond +/- and row order).

Enumerates every permutation of the levels, keeps those orthogonal to the sorted column c1 (one per
+/- pair), builds the full orthogonality matrix and counts cliques of every size.
usage: python3 crosscheck.py 7 8 9
"""
import sys, itertools
import numpy as np

def levels(n):
    return list(range(-(n - 1) // 2, (n - 1) // 2 + 1)) if n % 2 else list(range(-(n - 1), n, 2))

def run(n):
    lev = levels(n)
    E = []
    for p in itertools.permutations(lev):
        if sum(a * b for a, b in zip(lev, p)) != 0:
            continue
        first = next(x for x in p if x != 0)
        if first < 0:
            E.append(p)
    X = np.array(E, dtype=np.int64)
    A = (X @ X.T) == 0
    nbr = [set(np.nonzero(A[i, i + 1:])[0] + i + 1) for i in range(len(E))]
    counts = {1: len(E)}
    def rec(cand, size):
        for v in sorted(cand):
            counts[size] = counts.get(size, 0) + 1
            nxt = cand & nbr[v]
            if nxt:
                rec(nxt, size + 1)
    for v in range(len(E)):
        if nbr[v]:
            rec(nbr[v], 2)
    print(f"n={n}: |E|={len(E)}  cliques by size: {counts}  max columns: {max(counts) + 1}")

for a in sys.argv[1:]:
    run(int(a))
