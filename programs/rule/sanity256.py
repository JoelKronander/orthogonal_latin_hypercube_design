"""Projections and second-order correlations of the design with 256 runs of Theorem 3 (a) (Section 4.2).

    python3 sanity256.py

Reads designs/olh256_254_rule.txt (the output of `rule.py 8`: the field with 128 elements is F_2[t]/(f) with
f = t^7 + t^6 + t^3 + t + 1, and tau = t) and checks, with exact integer arithmetic:

1. Projections.  Cut the 256 levels of each column into 16 groups of 16 consecutive levels.  A pair of
   columns then puts every run into one of 256 cells.  Of the 32131 pairs of columns, 16256 have exactly
   one run in every cell, and 127 put all runs into 16 cells; 12192, 3048 and 508 pairs use 128, 64 and 32
   cells.  The 127 pairs are the columns u(g) and v(g / tau^2) of the rule, one pair for every
   non-zero g, and each of their 16 cells holds 16 runs.
2. Second-order correlations.  For columns c_i, c_j, c_l (j <= l, so squares are included) let p be the
   entrywise product of c_j and c_l.  Every column sums to zero, so the correlation between c_i and p is
       m / sqrt(S (|p|^2 - (sum p)^2 / n)),    m = c_i . p,    S = n (n^2 - 1) / 3.
   The largest absolute value over all i, j, l lies between 0.7385 and 0.7395 (the paper quotes 0.739), and
   the largest with a square (j = l) between 0.727 and 0.728.
3. Proposition 3 (Section 5).  The sum of m^2 over all ordered triples of columns is the sum of the cubes
   of the inner products of the runs (the first step of the proof of Proposition 3; in Lean,
   `proposition3_cubes`).  That sum is (n - 2)(n - 4) S^3 / n, the bound of Proposition 3 for 254 columns.

Needs numpy.  A few seconds.
"""
import math, os, sys
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs'))
from designs import design
import rule

n, k = 256, 254
X = np.array(design(n, k, '_rule'), dtype=np.int64)
S = n * (n * n - 1) // 3
ok = True

def report(good, text):
    global ok
    ok = ok and good
    print(('ok   ' if good else 'FAIL ') + text)

levels = list(range(-(n - 1), n, 2))
report(X.shape == (n, k) and all(sorted(X[:, j].tolist()) == levels for j in range(k))
       and not (X.T @ X - S * np.eye(k, dtype=np.int64)).any(),
       f'{n} runs, {k} columns: every column is a permutation of the levels, and the columns are orthogonal')

# 1. projections
cell = ((X + (n - 1)) // 2) // 16                     # the group of 16 levels, 0 to 15
count = {}
for a in range(k):
    code = cell[:, a:a + 1] * 16 + cell[:, a + 1:]    # the cell of every run, for the pairs (a, b) with b > a
    for b in range(code.shape[1]):
        used = len(np.unique(code[:, b]))
        count[used] = count.get(used, 0) + 1
pairs = k * (k - 1) // 2
report(sum(count.values()) == pairs == 32131 and count == {16: 127, 32: 508, 64: 3048, 128: 12192, 256: 16256},
       f'{pairs} pairs of columns on the 16 x 16 grid: {count.get(256)} with one run in every cell, '
       f'{count.get(16)} with all runs in 16 cells; cells used: pairs = {dict(sorted(count.items()))}')

# the 127 pairs with 16 cells are u(g) and v(g / tau^2).  rule.py lists the columns as u(1), ..., u(127),
# v(1), ..., v(127), with g the element of K whose coordinates are the binary digits of the number g.
m = 8
K, t1, t2 = rule.types(m); top = 1 << (m - 1); xs = np.arange(n)
def column(t, g):
    col = np.zeros(n, dtype=np.int64)
    for f, w in t:
        y = (f & top) | K.mul(f & (top - 1), g)
        col += w * (1 - 2 * np.array([bin(int(x) & y).count('1') & 1 for x in xs]))
    return col
same = all((X[:, g - 1] == column(t1, g)).all() and (X[:, 126 + g] == column(t2, g)).all() for g in range(1, 128))
tau = 2; fac = K.inv(K.pow(tau, m // 4))
good = same
for g in range(1, 128):
    a, b = g - 1, 126 + K.mul(g, fac)
    cells = np.unique(cell[:, a] * 16 + cell[:, b], return_counts=True)
    good = good and len(cells[0]) == 16 and set(cells[1].tolist()) == {16}
report(good, 'the file is the output of the rule, and the 127 pairs with 16 cells are u(g) and v(g / tau^2), with 16 runs in each cell')

# 2. second-order correlations: the squared correlation is n m^2 / (S v) with v = n |p|^2 - (sum p)^2
def bracket(lo, hi, squares_only):
    """lo/10^4 <= largest |correlation| <= hi/10^4, exactly; returns (good, largest as a float)."""
    below, above, best = True, False, 0.0
    for j in range(k):
        P = X[:, j:j + 1] * (X[:, j:j + 1] if squares_only else X[:, j:])
        v = n * (P * P).sum(axis=0) - P.sum(axis=0) ** 2            # exact in 64-bit integers: below 2^49
        M = np.abs(X.T @ P)                                          # k x (number of products), below 2^33
        for c in range(P.shape[1]):
            vc = int(v[c])
            if vc == 0: continue
            mmax = int(M[:, c].max())
            if 10 ** 8 * n * mmax * mmax > hi * hi * S * vc: below = False
            if 10 ** 8 * n * mmax * mmax >= lo * lo * S * vc: above = True
            best = max(best, math.sqrt(n * mmax * mmax / (S * vc)))
    return below and above, best

good, best = bracket(7385, 7395, False)
report(good, f'largest correlation of a column with a square or a product of two columns: {best:.4f}, between 0.7385 and 0.7395')
good, best = bracket(7270, 7280, True)
report(good, f'largest correlation of a column with a square of a column: {best:.4f}, between 0.727 and 0.728')

# 3. Proposition 3: the sum of the cubes of the inner products of the runs, with Python integers
B = (X @ X.T).tolist()
cubes = sum(b ** 3 for row in B for b in row)
report(n * cubes == k * (2 * k - n) * S ** 3,
       'the sum of the cubes of the inner products of the runs is (n - 2)(n - 4) S^3 / n, the bound of Proposition 3')

print('ALL CHECKS PASS' if ok else 'SOME CHECK FAILED')
sys.exit(0 if ok else 1)
