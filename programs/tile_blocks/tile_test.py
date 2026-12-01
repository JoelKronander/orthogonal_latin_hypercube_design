"""Test of an idea (not in the paper): Proposition 1 with blocks that shift in two directions.
Block size 9: a ring (shifts of Z_9) against a 3 x 3 tile (shifts of Z_3 x Z_3), for n = 24 and n = 25 runs
(18 columns).  For random admissible splits of the levels into a, b and the border, counts the arrangements
(a, b) with P_a(s) + P_b(s) = -sum(V^2) for all non-zero shifts s, for both kinds of block, and builds and
checks one full design with tile blocks if there is one.
usage: python3 tile_test.py <n> <number of splits> <seed>"""
import sys, itertools
import numpy as np

n, NSPLIT, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
q = 9; f = n - 2 * q
levels = np.array([2 * i - (n - 1) for i in range(n)]) if n % 2 == 0 else np.arange(n) - (n - 1) // 2
rng = np.random.default_rng(seed)
perms = np.array(list(itertools.permutations(range(q))), dtype=np.int8)
ring = [np.array([(t + s) % 9 for t in range(9)]) for s in (1, 2, 3, 4)]
tile = [np.array([3 * ((t // 3 + di) % 3) + (t % 3 + dj) % 3 for t in range(9)]) for di, dj in ((0, 1), (1, 0), (1, 1), (1, 2))]

def keys(vals, shifts, target=None):
    x = np.asarray(vals, dtype=np.int64)[perms]
    k = np.zeros(len(perms), dtype=np.int64)
    for sh in shifts:
        p = (x * x[:, sh]).sum(1)
        if target is not None: p = target - p
        k = k * 20011 + (p + 10000)
    return k

def count(a, b, c, shifts):
    ka, ca = np.unique(keys(a, shifts), return_counts=True)
    kb, cb = np.unique(keys(b, shifts, c), return_counts=True)
    _, ia, ib = np.intersect1d(ka, kb, return_indices=True)
    return int((ca[ia] * cb[ib]).sum())

def solutions(a, b, c, shifts):                      # one explicit solution
    ka = keys(a, shifts); kb = keys(b, shifts, c)
    common = np.intersect1d(ka, kb)
    if len(common) == 0: return None
    return np.asarray(a)[perms[np.argmax(ka == common[0])]], np.asarray(b)[perms[np.argmax(kb == common[0])]]

def border(V, W):                                    # an order of W with sum v w = 0
    for p in itertools.permutations(W):
        if sum(v * w for v, w in zip(V, p)) == 0: return list(p)
    return None

def build(a, b, V, W, shifts_of):                    # rows of (A, B), (-B^T, A^T), border
    A = np.array([[a[shifts_of(x, y)] for y in range(9)] for x in range(9)])
    B = np.array([[b[shifts_of(x, y)] for y in range(9)] for x in range(9)])
    top = np.hstack([A, B]); mid = np.hstack([-B.T, A.T])
    bor = np.array([[v] * 9 + [w] * 9 for v, w in zip(V, W)])
    return np.vstack([top, mid, bor])
tile_idx = lambda x, y: 3 * ((y // 3 - x // 3) % 3) + (y % 3 - x % 3) % 3
ring_idx = lambda x, y: (y - x) % 9

def check(X):
    S = int((levels ** 2).sum())
    return X.shape == (n, 18) and all(sorted(X[:, j]) == sorted(levels) for j in range(18)) and (X.T @ X == S * np.eye(18, dtype=int)).all()

tot = {'ring': 0, 'tile': 0}; has = {'ring': 0, 'tile': 0}; both = 0; done = 0; tried = 0; example = None
lev = list(levels); pos = {v: i for i, v in enumerate(lev)}
while done < NSPLIT:
    tried += 1
    order = rng.permutation(n)
    a = [lev[i] for i in order[:9]]; b = [lev[i] for i in order[9:18]]; W = [lev[i] for i in order[18:]]
    if any(-x in b for x in a): continue
    V = [v for v in lev if v not in a and -v not in b]
    c = -sum(v * v for v in V)
    if sum(a) ** 2 - sum(x * x for x in a) + sum(b) ** 2 - sum(x * x for x in b) != 8 * c: continue
    done += 1
    r = count(a, b, c, ring); t = count(a, b, c, tile)
    tot['ring'] += r; tot['tile'] += t; has['ring'] += r > 0; has['tile'] += t > 0; both += (r > 0 and t > 0)
    if t > 0 and example is None:
        Wo = border(V, W)
        if Wo is not None:
            aa, bb = solutions(a, b, c, tile)
            X = build(list(aa), list(bb), V, Wo, tile_idx)
            example = (list(map(int, aa)), list(map(int, bb)), list(zip(map(int, V), map(int, Wo))), bool(check(X)))
print(f"n = {n}: {done} admissible splits (from {tried} random splits)")
for g in ('ring', 'tile'):
    print(f"  {g}: splits with a solution {has[g]}, arrangements (a, b) that solve the equations {tot[g]}")
print(f"  splits with solutions of both kinds: {both}")
if example:
    aa, bb, bor, ok = example
    print("  a tile design:  a =", aa, " b =", bb, " border =", bor)
    print("  full design built and checked (columns are permutations of the levels, X^T X = S I):", ok)
