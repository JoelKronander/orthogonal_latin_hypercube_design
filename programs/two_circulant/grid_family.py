"""Grid designs (Section 4.1 of the paper): checks, with exact integer arithmetic.

    python3 grid_family.py             the checks below
    python3 grid_family.py select F    F has SOLUTION lines of grid_family.c: prints the largest second-order
                                       correlation of every design, smallest first

A design of Proposition 1 is a grid design if a_t + i b_t = (e + g i)(x_t + i y_t) with e + g i = (1 + i)(c + d i)
and c^2 + d^2 = n + 1.  Checked for designs/olh16_14.txt (e + g i = 3 + 5 i, I = 13), designs/olh28_26.txt (3 + 7 i, I = 12) and
designs/olh40_38.txt (1 + 9 i, I = 9):
 1. the sequences x, y are integers, P_x(s) + P_y(s) = -(n - 1)/3 for every s, and
    P_a(s) + P_b(s) = (e^2 + g^2)(P_x(s) + P_y(s));
 2. I^2 = -1 and g = I e modulo n + 1, the levels are different modulo n + 1, and in every run the entry of
    column q + j is I times the entry of column j modulo n + 1;
 3. the n points of the columns j and q + j are the same set for every j, it is unchanged by a quarter turn,
    and two of its points are at squared distance at least 4 (n + 1), with equality for some pair.
Also: 4. the complete list of grid designs with 16 runs, 18 for each of the four borders (places up to the
multipliers), and none of the other designs with n - 2 columns in ../../designs is a grid design.
"""
import itertools, math, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'designs'))
from designs import design
from check_designs import two_circulant

def P(x, s): q = len(x); return sum(x[t] * x[(t + s) % q] for t in range(q))
def lev(x, p): x %= p; return x if x % 2 else x - p
GRID = {(16, 14, ''): (3, 5, 13), (28, 26, ''): (3, 7, 12), (40, 38, ''): (1, 9, 9), (52, 50, '_grid'): (5, 9, 23)}
ODD_GRID = {(53, 50, ''): (2, -7, 23)}
ok = True
def report(good, text):
    global ok; ok = ok and good; print(('ok   ' if good else 'FAIL ') + text)

def second_order(X):
    n, k = len(X), len(X[0]); S = n * (n * n - 1) // 3; cols = list(zip(*X)); best = 0.0
    for j in range(k):
        for l in range(j, k):
            p = [x * y for x, y in zip(cols[j], cols[l])]; v = n * sum(x * x for x in p) - sum(p) ** 2
            for i in range(k):
                m = sum(x * y for x, y in zip(cols[i], p)); best = max(best, n * m * m / (S * v))
    return math.sqrt(best)

def is_grid(n, a, b):
    p = n + 1; q = len(a)
    for I in [x for x in range(1, p) if (x * x + 1) % p == 0]:
        for sh in range(q):
            bs = b[sh:] + b[:sh]
            for bb in (bs, [bs[-t % q] for t in range(q)]):
                for aa in (a, [-x for x in a]):
                    if all((bb[t] - I * aa[t]) % p == 0 for t in range(q)): return True
    return False

if len(sys.argv) > 2 and sys.argv[1] == 'select':
    rows = []
    for line in open(sys.argv[2]):
        m = re.match(r'SOLUTION n=(\d+) u=(-?\d+) r=(-?\d+) a=\[(.*?)\] b=\[(.*?)\]', line)
        if m:
            a = [int(v) for v in m[4].split(',')]; b = [int(v) for v in m[5].split(',')]; u, r = int(m[2]), int(m[3])
            rows.append((second_order(two_circulant(len(a), a, b, [(u, r), (r, -u)])), a, b))
    for c, a, b in sorted(rows): print('%.4f  a = %s  b = %s' % (c, a, b))
    sys.exit(0)

for (n, k, tag), (e, g, I) in GRID.items():
    X = design(n, k, tag); q = k // 2; p = n + 1; a, b = X[0][:q], X[0][q:]; N = e * e + g * g
    u = [(x * e + y * g) // N for x, y in zip(a, b)]; v = [(y * e - x * g) // N for x, y in zip(a, b)]
    report(all(x == e * s - g * w and y == g * s + e * w for x, y, s, w in zip(a, b, u, v)) and N == 2 * p
           and all(P(u, s) + P(v, s) == -(n - 1) // 3 and P(a, s) + P(b, s) == N * (P(u, s) + P(v, s)) for s in range(1, q)),
           f'{n} runs: a + i b = ({e} + {g} i)(x + i y), P_x + P_y = {-(n - 1) // 3} at every lag; x = {u}, y = {v}')
    levels = list(range(-(n - 1), n, 2))
    report((I * I + 1) % p == 0 and (g - I * e) % p == 0 and len({x % p for x in levels}) == n
           and all((row[q + j] - I * row[j]) % p == 0 for row in X for j in range(q)),
           f'{n} runs: I = {I}, column q + j is I times column j modulo {p} in every run')
    pts = {(row[0], row[q]) for row in X}
    d2 = min((x - z) ** 2 + (y - w) ** 2 for (x, y), (z, w) in itertools.combinations(sorted(pts), 2))
    report(all({(row[j], row[q + j]) for row in X} == pts for j in range(q)) and pts == {(x, lev(I * x, p)) for x in levels}
           and {(-y, x) for x, y in pts} == pts and d2 == 4 * p,
           f'{n} runs: the points of the columns j and q + j are the same grid for every j; smallest squared distance {d2} = 4 * {p}')

for (n, k, tag), (e, g, I) in ODD_GRID.items():
    X = design(n, k, tag); q = k // 2; p = n; N = e * e + g * g
    a = [v // 2 for v in X[0][:q]]; b = [v // 2 for v in X[0][q:]]
    u = [(x * e + y * g) // N for x, y in zip(a, b)]; v = [(y * e - x * g) // N for x, y in zip(a, b)]
    report(all(x == e * s - g * w and y == g * s + e * w for x, y, s, w in zip(a, b, u, v)) and N == p
           and all(P(u, s) + P(v, s) == -(n + 1) // 6 and P(a, s) + P(b, s) == N * (P(u, s) + P(v, s)) for s in range(1, q)),
           f'{n} runs: centred a + i b = ({e} {"-" if g < 0 else "+"} {abs(g)} i)(x + i y), P_x + P_y = {-(n + 1) // 6} at every lag; x = {u}, y = {v}')
    levels = list(range(-(n - 1), n, 2))
    clev = lambda x, pp: ((x % pp) - pp) if (x % pp) > pp // 2 else (x % pp)
    report((I * I + 1) % p == 0 and (g - I * e) % p == 0 and len({x % p for x in levels}) == n
           and all((row[q + j] - I * row[j]) % p == 0 for row in X for j in range(q)),
           f'{n} runs: I = {I}, column q + j is I times column j modulo {p} in every run')
    pts = {(row[0], row[q]) for row in X}
    d2 = min((x - z) ** 2 + (y - w) ** 2 for (x, y), (z, w) in itertools.combinations(sorted(pts), 2))
    report(all({(row[j], row[q + j]) for row in X} == pts for j in range(q))
           and pts == {(2 * x, 2 * clev(I * x, p)) for x in range(-(n - 1) // 2, (n - 1) // 2 + 1)}
           and {(-y, x) for x, y in pts} == pts and d2 == 4 * p,
           f'{n} runs: the points of the columns j and q + j are the same grid for every j; smallest squared distance {d2} = 4 * {p}')

counts = []
for u0, r0 in [(1, 13), (13, 1), (7, 11), (11, 7)]:
    n, q, p = 16, 7, 17; I = (u0 * pow(-r0, -1, p)) % p; C = u0 * u0 + r0 * r0; used = {u0, r0}; ym = []
    for m in range(1, n, 2):
        if m not in used: used |= {m, abs(lev(I * m, p))}; ym.append(m)
    cnt = 0
    for mask in range(1 << len(ym)):
        vals = [s * (abs(lev(I * y, p)) if mask >> i & 1 else y) for i, y in enumerate(ym) for s in (1, -1)]
        for perm in itertools.permutations(vals[1:]):
            a = [-r0, vals[0]] + list(perm); b = [u0] + [lev(I * x, p) for x in a[1:]]
            cnt += all(P(a, s) + P(b, s) == -C for s in (1, 2, 3))
    counts.append(cnt)
report(counts == [18, 18, 18, 18], f'16 runs: grid designs for the borders (1, 13), (13, 1), (7, 11), (11, 7), places up to the multipliers: {counts}')
others = [(16, 14, '_2'), (28, 26, '_2'), (40, 38, '_2'), (40, 38, '_3'), (40, 38, '_4'), (40, 38, '_5'), (52, 50, '')]
flags = [is_grid(n, design(n, k, t)[0][:k // 2], design(n, k, t)[0][k // 2:]) for n, k, t in others]
report(not any(flags) and all(is_grid(n, design(n, k, tag)[0][:k // 2], design(n, k, tag)[0][k // 2:]) for n, k, tag in GRID),
       'the designs with 16, 28, 40 runs (Theorem 2) and olh52_50_grid.txt are grid designs; the other seven designs with n - 2 columns from Proposition 1 are not')
print('ALL CHECKS PASS' if ok else 'SOME CHECK FAILED'); sys.exit(0 if ok else 1)
