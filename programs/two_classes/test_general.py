"""Tests the argument of Theorem 6 (two classes) on integer matrices that are NOT Latin hypercubes.
X: n x (n-2), odd entries, columns mutually orthogonal, each of squared length S = n*A, each summing to zero.
Claim: if A is odd and squarefree, the integer vector m orthogonal to all columns and to (1,...,1) has
all |m_i| equal.  Also checks every intermediate identity of the proof."""
import itertools, sys
from math import gcd, isqrt
from fractions import Fraction

def squarefree(a):
    p = 2
    while p * p <= a:
        if a % (p * p) == 0: return False
        p += 1
    return True

def kernel(cols, n):
    """integer vector orthogonal to the given n-1 vectors (exact, by Gaussian elimination over Q)"""
    rows = [[Fraction(v) for v in c] for c in cols]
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
    assert len(free) == 1, 'kernel is not one-dimensional'
    f = free[0]; m = [Fraction(0)] * n; m[f] = Fraction(1)
    for i, c in enumerate(piv): m[c] = -rows[i][f]
    den = 1
    for v in m: den = den * v.denominator // gcd(den, v.denominator)
    m = [int(v * den) for v in m]
    g = 0
    for v in m: g = gcd(g, abs(v))
    return [v // g for v in m]

def check(cols, n, A, stats):
    S = n * A; k = n - 2
    m = kernel(cols + [[1] * n], n)
    M = sum(v * v for v in m)
    assert sum(m) == 0 and all(sum(a * b for a, b in zip(m, c)) == 0 for c in cols)
    rows = [[c[i] for c in cols] for i in range(n)]
    g = [[sum(a * b for a, b in zip(rows[i], rows[j])) for j in range(n)] for i in range(n)]
    q = [[(S if i == j else 0) - A - g[i][j] for j in range(n)] for i in range(n)]
    t = [q[i][i] for i in range(n)]
    assert all(M * q[i][j] == S * m[i] * m[j] for i in range(n) for j in range(n)), 'identity M q = S m m'
    assert sum(t) == S, 'sum of t'
    r = isqrt(n * M); assert r * r == n * M, 'n M is a square'
    for i in range(n):
        s = isqrt(A * t[i]); assert s * s == A * t[i], 'A t_i is a square'
    two = len(set(abs(v) for v in m)) == 1
    key = (A % 2 == 1, squarefree(A))
    stats.setdefault(key, [0, 0])[0 if two else 1] += 1
    if not two and A % 2 == 1 and squarefree(A):
        print('COUNTEREXAMPLE', n, A, cols, m); sys.exit(1)
    return two, m

def columns(n, A):
    S = n * A; b = isqrt(S); odd = [v for v in range(-b, b + 1) if v % 2]
    out = []
    def rec(pre, s, sq):
        if len(pre) == n:
            if s == 0 and sq == S: out.append(tuple(pre))
            return
        left = n - len(pre)
        for v in odd:
            if sq + v * v + (left - 1) <= S: rec(pre + [v], s + v, sq + v * v)
    rec([], 0, 0)
    return out

def search(n, A, stats, limit):
    C = columns(n, A)
    if len(C) > 60000: return 0, len(C)
    found = 0
    first = [c for c in C if list(c) == sorted(c)]          # first column sorted: a row permutation
    def rec(chosen, cand):
        nonlocal found
        if found >= limit: return
        if len(chosen) == n - 2:
            check([list(c) for c in chosen], n, A, stats); found += 1; return
        for idx, c in enumerate(cand):
            nxt = [d for d in cand[idx + 1:] if sum(a * b for a, b in zip(c, d)) == 0]
            if len(nxt) + len(chosen) + 1 >= n - 2: rec(chosen + [c], nxt)
            if found >= limit: return
    for f in first:
        rec([f], [d for d in C if d > f or True if sum(a * b for a, b in zip(f, d)) == 0 and d != f])
        if found >= limit: break
    return found, len(C)

stats = {}
for A in range(1, 60):
    f, nc = search(4, A, stats, 10**6)
    if f: print('n=4 A=%2d (odd %s, squarefree %s): %d candidate columns, %d matrices' % (A, A % 2 == 1, squarefree(A), nc, f))
print('n=4:', {('A odd' if k[0] else 'A even', 'squarefree' if k[1] else 'not squarefree'): {'all |m_i| equal': v[0], 'not': v[1]} for k, v in stats.items()})
stats = {}
for A in range(1, 12):
    f, nc = search(8, A, stats, 400)
    print('n=8 A=%2d (odd %s, squarefree %s): %d candidate columns, %d matrices checked' % (A, A % 2 == 1, squarefree(A), nc, f), flush=True)
print('n=8:', {('A odd' if k[0] else 'A even', 'squarefree' if k[1] else 'not squarefree'): {'all |m_i| equal': v[0], 'not': v[1]} for k, v in stats.items()})
