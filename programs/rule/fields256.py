"""The design with 256 runs of Theorem 3 (a) for every choice of the primitive element tau (Section 4.2).

    python3 fields256.py

The field with 128 elements is F_2[t]/(f) for an irreducible polynomial f of degree 7, with tau = t.  There are
18 such polynomials, and every element of the field other than 0 and 1 is primitive, so these are all choices of
tau up to the automorphisms of the field, which only reorder the runs and the columns.  For each f the program
builds the design of the rule (rule.py, with this f) and computes, with exact integer arithmetic:

- that it is an orthogonal Latin hypercube with 256 runs and 254 columns;
- the number of pairs of columns with one run in every cell of the 16 x 16 grid, and with all runs in 16 cells;
- the largest correlation between a column and a square or a product of two columns.

It checks what the paper says: 127 pairs with 16 cells for every f; between 10160 and 16256 pairs with one run in
every cell; the largest correlation between 0.7385 and 0.7550 for every f; and for f = t^7 + t^6 + t^3 + t + 1,
the field of rule.py and of designs/olh256_254_rule.txt, 16256 pairs and a correlation below 0.7395, the
smallest of the 18.  Needs numpy.  About 10 seconds.
"""
import math, sys
import numpy as np
import rule

m, n, k = 8, 256, 254
S = n * (n * n - 1) // 3

def irreducibles(d):
    out = []
    for f in range((1 << d) | 1, 1 << (d + 1), 2):
        for g in range(2, 1 << (d // 2 + 1)):
            r, dg = f, g.bit_length() - 1
            while r and r.bit_length() - 1 >= dg: r ^= g << (r.bit_length() - 1 - dg)
            if r == 0: break
        else:
            out.append(f)
    return out

def build(f):
    rule.IRR[m - 1] = f
    K, t1, t2 = rule.types(m); top = 1 << (m - 1)
    xs = np.arange(n); par = np.array([bin(v).count('1') & 1 for v in range(n)], dtype=np.int64)
    cols = []
    for t in (t1, t2):
        for g in range(1, top):
            col = np.zeros(n, dtype=np.int64)
            for fl, w in t:
                col += w * (1 - 2 * par[xs & ((fl & top) | K.mul(fl & (top - 1), g))])
            cols.append(col)
    return np.array(cols).T

def cells(X):
    C = (X + n - 1) // 32; count = {}
    for a in range(k - 1):
        code = np.sort(16 * C[:, a:a + 1] + C[:, a + 1:], axis=0)
        used = (np.diff(code, axis=0) != 0).sum(axis=0) + 1
        for u, c in zip(*np.unique(used, return_counts=True)): count[int(u)] = count.get(int(u), 0) + int(c)
    return count

def correlation(X):
    """the largest squared correlation as an exact fraction (numerator, denominator)"""
    Xf = X.astype(np.float64); best = (0, 1)        # every number below is an integer under 2^53, so exact
    for j in range(k):
        P = Xf[:, j:j + 1] * Xf[:, j:]
        v = (n * (P * P).sum(axis=0) - P.sum(axis=0) ** 2).astype(np.int64).tolist()
        M = np.abs(Xf.T @ P).max(axis=0).astype(np.int64).tolist()
        for vc, mc in zip(v, M):
            if vc and n * mc * mc * best[1] > best[0] * S * vc: best = (n * mc * mc, S * vc)
    return best

levels = np.arange(-(n - 1), n, 2)
rows = []; ok = True
saved = rule.IRR[m - 1]
polys = irreducibles(m - 1)
for f in polys:
    X = build(f)
    olh = all((np.sort(X[:, j]) == levels).all() for j in range(k)) and not (X.T @ X - S * np.eye(k, dtype=np.int64)).any()
    cnt = cells(X); num, den = correlation(X)
    rows.append((f, olh, cnt, num, den))
    print(f"f = {f:#010b}: orthogonal Latin hypercube {olh}; pairs with 256 cells {cnt.get(256, 0)}, with 16 cells {cnt.get(16, 0)}; "
          f"largest correlation {math.sqrt(num / den):.4f}")
rule.IRR[m - 1] = saved
between = lambda num, den, lo, hi: lo * lo * den <= 10 ** 8 * num <= hi * hi * den
checks = [
    (len(polys) == 18, '18 irreducible polynomials of degree 7'),
    (all(r[1] for r in rows), 'every design is an orthogonal Latin hypercube with 256 runs and 254 columns'),
    (all(r[2].get(16) == 127 and min(r[2]) == 16 for r in rows), '127 pairs of columns with all runs in 16 cells, for every f'),
    (min(r[2][256] for r in rows) == 10160 and max(r[2][256] for r in rows) == 16256, 'between 10160 and 16256 pairs with one run in every cell'),
    (all(between(r[3], r[4], 7385, 7550) for r in rows), 'the largest correlation is between 0.7385 and 0.7550 for every f'),
]
mine = [r for r in rows if r[0] == saved][0]
checks.append((saved == 0b11001011 and mine[2][256] == 16256 and between(mine[3], mine[4], 7385, 7395)
               and all(mine[3] * r[4] <= r[3] * mine[4] for r in rows),
               'f = t^7 + t^6 + t^3 + t + 1 (rule.py): 16256 pairs, correlation below 0.7395, the smallest of the 18'))
for good, text in checks:
    ok = ok and good; print(('ok   ' if good else 'FAIL ') + text)
print('ALL CHECKS PASS' if ok else 'SOME CHECK FAILED')
sys.exit(0 if ok else 1)
