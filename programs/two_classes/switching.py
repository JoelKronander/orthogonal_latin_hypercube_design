"""Switching.  For a set T of runs of an orthogonal design, replace every run x_i (i in T) by 2c - x_i,
where c is the mean of the runs of T.  This is X -> H X with H = I - 2 P_T (P_T the centring projection
on the coordinates of T), an orthogonal matrix that fixes the all-ones vector: the columns stay mutually
orthogonal with the same lengths and sums, and the vector orthogonal to them becomes H w.  The columns stay
permutations of the levels exactly when, in every column, the entries of T are symmetric about their mean.

For a design with two classes (w = +-1) and three runs T, two from one class and one from the other,
H w is, up to a factor, (5, -1, -1) on T and +-3 elsewhere: the mildest vector s other than +-3 that
patterns28.py lists for 28 runs.  So a design with 28 runs, 26 columns and two classes in which three such
runs form an arithmetic progression in every column would give a design without two classes.

    python3 switching.py 6       (4 seconds)

1. For each design with n - 2 columns in ../../designs: all sets T with 3 <= |T| <= TMAX that can be
   switched (TMAX = 4 for 40 runs).  Result for TMAX = 6: none, in any of the seven designs.
2. Checks the statements above on the design with 28 runs, for a set T that cannot be switched: the
   result, times 3, has mutually orthogonal columns with the same lengths and sums, and H w is as said."""
import itertools, json, os, re, sys
import numpy as np
from fractions import Fraction
from math import gcd

DES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs')
TMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6

def load(name):
    if name.endswith('.txt'):
        return np.array([[int(t) for t in re.split(r'[ ,\t]+', l.strip())] for l in open(os.path.join(DES, name)) if l.strip() and not l.startswith('#')], dtype=np.int64)
    key = name
    return np.array(json.load(open(os.path.join(DES, 'all_designs.json')))[key]['X'], dtype=np.int64)

def kernel(X):
    n, k = X.shape
    rows = [[Fraction(int(v)) for v in X[:, l]] for l in range(k)] + [[Fraction(1)] * n]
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
    free = [c for c in range(n) if c not in piv]; assert len(free) == 1
    f = free[0]; m = [Fraction(0)] * n; m[f] = Fraction(1)
    for i, c in enumerate(piv): m[c] = -rows[i][f]
    den = 1
    for v in m: den = den * v.denominator // gcd(den, v.denominator)
    m = [int(v * den) for v in m]; g = 0
    for v in m: g = gcd(g, abs(v))
    return np.array([v // g for v in m])

def switchable(X, T):
    sub = np.sort(X[list(T), :], axis=0)
    s = sub + sub[::-1]
    return bool((s == s[0]).all())

def switch(X, T):
    T = list(T); Y = X.copy()
    tot = X[T, :].sum(axis=0)                       # 2c - x = (2 tot - |T| x)/|T|
    Y[T, :] = (2 * tot - len(T) * X[T, :]) // len(T)
    return Y

for name in ['olh16_14_rule.txt', '16,14', '28,26', 'olh40_38.txt', 'olh40_38_2.txt', 'olh40_38_3.txt', 'olh40_38_4.txt']:
    X = load(name); n, k = X.shape
    w = kernel(X); cls = np.sign(w)
    found = []
    for t in range(3, TMAX + 1):
        if n > 30 and t > 4: break
        cnt = 0
        for T in itertools.combinations(range(n), t):
            # quick reject on the first column
            v = np.sort(X[list(T), 0]); 
            if not (v + v[::-1] == v[0] + v[-1]).all(): continue
            if switchable(X, T):
                cnt += 1; found.append(T)
        print('%-18s n=%d: sets of %d runs that can be switched: %d' % (name, n, t, cnt), flush=True)
    for T in found[:5]:
        Y = switch(X, T); w2 = kernel(Y)
        ok = (Y.T @ Y == X.T @ X).all() and all(sorted(Y[:, l]) == sorted(X[:, l]) for l in range(k))
        print('   T =', T, 'classes', [int(cls[i]) for i in T], 'new design is an OLH:', ok, ' |w| values:', sorted(set(abs(int(v)) for v in w2)))
# the identity itself, on a set that cannot be switched (the result is not a Latin hypercube, but stays orthogonal)
X = load('28,26'); w = kernel(X)
T = (0, 1, 15) if np.sign(w[0]) != np.sign(w[15]) else (0, 1, 14)
print('classes of T:', [int(np.sign(w[i])) for i in T])
Tl = list(T); c3 = X[Tl, :].sum(axis=0)             # 3c
Y3 = 3 * X.copy(); Y3[Tl, :] = 2 * c3 - 3 * X[Tl, :]   # 3 * (H X)
print('3HX: columns orthogonal with the same lengths:', (Y3.T @ Y3 == 9 * (X.T @ X)).all(), ' column sums zero:', (Y3.sum(axis=0) == 0).all())
print('H w (times 3/gcd):', sorted(int(v) for v in kernel(Y3)))
