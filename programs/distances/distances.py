"""Distances between the runs of every design of ../../designs (Section 5 of the paper).

    python3 distances.py

Integer scaling; S = n(n^2 - 1)/3 is the squared length of a column.  For every design the script prints the
smallest squared distance between two runs and the bound 2kS/n of Theorem 5, and it stops with an error
if a design with k <= n - 2 columns exceeds the bound.  The designs that attain the bound are listed with
their classes of runs: two runs are in the same class when their squared distance is 2S.
At the end the script checks nine designs that attain the bound, among them those that Section 5 names: all squared distances between two runs
are 2kS/n or 2S, and both occur.
Exact integer arithmetic (NumPy int64).
"""
import os, sys
from fractions import Fraction
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs'))
from designs import all_designs

def to_int_scaling(rows):
    X = np.array(rows, dtype=np.int64); n = X.shape[0]
    assert sorted(X[:, 0]) == list(range(-(n - 1), n, 2))
    return X

def sqdist(X):
    G = X @ X.T; d = np.diag(G)
    return d[:, None] + d[None, :] - 2 * G

def classes(X):
    """Labels of the runs: same label when the squared distance is 2S."""
    n = X.shape[0]; S = n * (n * n - 1) // 3; D2 = sqdist(X)
    lab = [-1] * n; g = 0
    for i in range(n):
        if lab[i] < 0:
            for j in range(n):
                if i == j or D2[i, j] == 2 * S: lab[j] = g
            g += 1
    return lab, g

# The designs that Section 5 of the paper lists as attaining the bound (name in ../../designs, runs, columns)
SECTION5 = [('olh16_14', 16, 14), ('olh28_26', 28, 26), ('olh40_38', 40, 38), ('olh52_50', 52, 50),
            ('olh256_254_rule', 256, 254), ('designs_fc.json 56,52', 56, 52), ('olh64_60_rule', 64, 60),
            ('designs_fc.json 32,28', 32, 28), ('designs_fc.json 40,36', 40, 36)]

if __name__ == '__main__':
    count = 0; found = {}
    for name, rows in all_designs():
        X = to_int_scaling(rows); n, k = X.shape; S = n * (n * n - 1) // 3
        D2 = sqdist(X); vals = D2[np.triu_indices(n, 1)]; dmin = int(vals.min())
        bound = Fraction(2 * k * S, n); count += 1
        if k <= n - 2 and dmin > bound: sys.exit(f"{name}: smallest squared distance {dmin} exceeds the bound {bound}")
        line = f"{name}: {n} runs, {k} columns, smallest squared distance {dmin}, bound {bound}"
        if dmin == bound:
            lab, g = classes(X)
            sizes = sorted(lab.count(c) for c in range(g))
            zero = all((X[[i for i in range(n) if lab[i] == c]].sum(0) == 0).all() for c in range(g))
            line += f"  ATTAINED; distances {sorted(set(vals.tolist()))}; {g} classes of sizes {sizes}; column sums zero on every class: {zero}"
        print(line)
        found[name] = (n, k, sorted(set(vals.tolist())))
    print(f"{count} designs; none exceeds the bound of Theorem 5")
    print("The designs of Section 5: every two runs are at squared distance 2kS/n or 2S, and both occur")
    for name, n, k in SECTION5:
        S = n * (n * n - 1) // 3
        ok = found[name] == (n, k, [2 * k * S // n, 2 * S]) and (2 * k * S) % n == 0
        print(f"{'ok  ' if ok else 'FAIL'} {name}: {n} runs, {k} columns, squared distances {found[name][2]}")
        if not ok: sys.exit(1)
