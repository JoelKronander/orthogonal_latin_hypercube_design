"""Projections and second-order correlations of the design with 256 runs of Theorem 3 (a) (Section 4.2).

    python3 sanity256.py

Reads designs/olh256_254_rule.txt (the output of `rule.py 8`) and checks, with exact integer arithmetic:

1. Projections.  Cut the 256 levels of each column into 16 groups of 16 consecutive levels.  A pair of
   columns then puts every run into one of 256 cells.  Of the 32131 pairs of columns, 16256 have exactly
   one run in every cell, and 127 put all runs into 16 cells.
2. Second-order correlations.  For columns c_i, c_j, c_l (j <= l, so squares are included) let p be the
   entrywise product of c_j and c_l.  Every column sums to zero, so the correlation between c_i and p is
       m / sqrt(S (|p|^2 - (sum p)^2 / n)),    m = c_i . p,    S = n (n^2 - 1) / 3.
   The largest absolute value over all i, j, l lies between 0.7405 and 0.7415 (the paper quotes 0.741), and
   the largest with a square (j = l) between 0.727 and 0.728.

Needs numpy.  A few seconds.
"""
import math, os, sys
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs'))
from designs import design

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
report(sum(count.values()) == pairs == 32131 and count.get(256) == 16256 and count.get(16) == 127,
       f'{pairs} pairs of columns on the 16 x 16 grid: {count.get(256)} with one run in every cell, '
       f'{count.get(16)} with all runs in 16 cells; cells used: pairs = {dict(sorted(count.items()))}')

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

good, best = bracket(7405, 7415, False)
report(good, f'largest correlation of a column with a square or a product of two columns: {best:.4f}, between 0.7405 and 0.7415')
good, best = bracket(7270, 7280, True)
report(good, f'largest correlation of a column with a square of a column: {best:.4f}, between 0.727 and 0.728')

print('ALL CHECKS PASS' if ok else 'SOME CHECK FAILED')
sys.exit(0 if ok else 1)
