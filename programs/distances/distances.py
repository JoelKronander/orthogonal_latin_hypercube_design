"""Distances between the runs of every design of ../../designs (Section 4.7 of the paper).

    python3 distances.py

Integer scaling; S = n(n^2 - 1)/3 is the squared length of a column.  For every design the script prints the
smallest squared distance between two runs and the bound 2kS/n of Proposition 6, and it stops with an error
if a design with k <= n - 2 columns exceeds the bound.  The designs that attain the bound are listed with
their classes of runs: two runs are in the same class when their squared distance is 2S.
Exact integer arithmetic (NumPy int64).
"""
import json, os, re, sys
from fractions import Fraction
import numpy as np

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs')

def read_txt(path):
    designs, cur = [], []
    for line in open(path):
        s = line.strip()
        if s and re.fullmatch(r'[-\d\s,]+', s):
            cur.append([int(v) for v in s.replace(',', ' ').split()])
        elif cur:
            designs.append(cur); cur = []
    if cur: designs.append(cur)
    return designs

def to_int_scaling(rows):
    X = np.array(rows, dtype=np.int64); n = X.shape[0]
    if n % 2 == 1 and X.max() == (n - 1) // 2: X = 2 * X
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

def all_designs():
    for fn in sorted(os.listdir(D)):
        p = os.path.join(D, fn)
        if fn.endswith('.txt'):
            ds = read_txt(p)
            for i, rows in enumerate(ds): yield (fn if len(ds) == 1 else f"{fn}[{i + 1}]"), rows
        elif fn == 'designs_fc.json':
            for e in json.load(open(p)): yield f"designs_fc.json n={e['n']} border={e['border_rows']}", e['rows']
        elif fn == 'all_designs.json':
            for key, v in json.load(open(p)).items(): yield f"all_designs.json {key}", v['X']

if __name__ == '__main__':
    count = 0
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
    print(f"{count} designs; none exceeds the bound of Proposition 6")
