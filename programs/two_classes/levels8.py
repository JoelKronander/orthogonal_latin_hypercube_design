"""Arrays with 8 rows and 6 mutually orthogonal columns, each column a permutation of a symmetric set of
8 odd levels {+-p1, +-p2, +-p3, +-p4}.  For every level set with p4 <= PMAX and no common factor: all
arrays whose first column is (p1, p2, p3, p4, -p1, -p2, -p3, -p4) (any array can be brought to this form by
reordering rows), the other columns up to sign and order.  For each array: the integer vector w orthogonal
to the columns and to the all-ones vector, and whether all |w_i| are equal (two classes).

    python3 levels8.py 41        (7 seconds)

Result for PMAX = 41: 51 level sets have arrays.  A = (p1^2+p2^2+p3^2+p4^2)/4 is squarefree for 29 of
them: 932 arrays, all with two classes (Theorem 6 for integer arrays).  It is not squarefree for 22:
1180 arrays, of which 632 have two classes, 540 have w equal to a permutation of the levels (the array has
a seventh orthogonal column), and 8 have neither: levels +-5, +-7, +-11, +-17 (A = 121), |w| =
(5, 5, 5, 7, 7, 7, 11, 25).  So the hypothesis of Theorem 6 cannot be dropped for arrays whose columns are
permutations of a symmetric set of levels; the equally spaced levels of a Latin hypercube with 8 runs,
+-1, +-3, +-5, +-7, have no such array at all."""
import itertools, sys
import numpy as np
from math import gcd
from fractions import Fraction

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 41
perms = np.array(list(itertools.permutations(range(8))), dtype=np.int8)      # 40320 x 8

def squarefree(a):
    p = 2
    while p * p <= a:
        if a % (p * p) == 0: return False
        p += 1
    return True

def kernel(cols):
    n = 8
    rows = [[Fraction(int(v)) for v in c] for c in cols] + [[Fraction(1)] * n]
    piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        rows[r] = [v / rows[r][c] for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    assert len(free) == 1
    f = free[0]; m = [Fraction(0)] * n; m[f] = Fraction(1)
    for i, c in enumerate(piv): m[c] = -rows[i][f]
    den = 1
    for v in m: den = den * v.denominator // gcd(den, v.denominator)
    m = [int(v * den) for v in m]
    g = 0
    for v in m: g = gcd(g, abs(v))
    return [v // g for v in m]

def cliques(adj, size):
    """all cliques of the given size; adj[i] = bitmask of neighbours with larger index"""
    out = []
    def rec(chosen, cand):
        if len(chosen) == size: out.append(tuple(chosen)); return
        c = cand
        while c:
            v = (c & -c).bit_length() - 1; c &= c - 1
            nc = cand & adj[v] & ~((1 << (v + 1)) - 1)
            if bin(nc).count('1') >= size - len(chosen) - 1:
                rec(chosen + [v], nc)
    rec([], (1 << len(adj)) - 1)
    return out

tot = {}
for ps in itertools.combinations(range(1, PMAX + 1, 2), 4):
    if gcd(gcd(ps[0], ps[1]), gcd(ps[2], ps[3])) != 1: continue
    A4 = sum(p * p for p in ps)          # = 4A
    A = A4 // 4
    L = np.array(list(ps) + [-p for p in ps], dtype=np.int64)
    first = L.copy()
    V = L[perms]                                            # all columns
    V = V[(V @ first) == 0]
    V = V[V[:, 0] > 0]                                      # one of each pair +-column
    M = len(V)
    if M < 5: continue
    G = (V @ V.T) == 0
    adj = [int(''.join('1' if G[i, j] and j > i else '0' for j in range(M - 1, -1, -1)), 2) for i in range(M)]
    cl = cliques(adj, 5)
    if not cl: continue
    pats = {}
    for c in cl:
        cols = [first] + [V[i] for i in c]
        w = kernel(cols)
        pat = tuple(sorted(abs(v) for v in w))
        pats[pat] = pats.get(pat, 0) + 1
    two = sum(v for p, v in pats.items() if len(set(p)) == 1)
    key = ('A squarefree' if squarefree(A) else 'A not squarefree')
    t = tot.setdefault(key, [0, 0, 0, 0]); t[0] += 1; t[1] += len(cl); t[2] += two; t[3] += len(cl) - two
    print('levels +-%s  A=%d %s: %d arrays, %d with two classes; |w| patterns %s'
          % (ps, A, 'squarefree' if squarefree(A) else 'NOT squarefree', len(cl), two, dict(pats)), flush=True)
print('totals (level sets with arrays, arrays, two classes, not):', tot)
