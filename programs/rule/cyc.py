# The rule in its cyclic form (the form of the Lean proof).  m = 2^k, h = m/2, d = m-1, Q = 2^d - 1.
#   v(j) = t^j in F_2[t]/(f) as a coordinate vector (v(j) = e_j for j < d).
#   spec1 j = [(p[h-1-f], (0, v(j+f))) : f < h] ++ [(-q[e], (1, v(j+h-1+e))) : e < h]
#   spec2 j = [(q[h-1-f], (0, v(j+f))) : f < h] ++ [( p[e], (1, v(j+h-1+e))) : e < h]      for j = 0, ..., Q-1
#   With g = t^(j+h-1) these are the columns u(g) and v(g) of rule.py.
#   column(x) = sum over (w, (eps, y)) of w * (-1)^(eps*delta + <y, xi>),  x = (delta, xi).
import sys
import numpy as np
POLY = {3: 0b1011, 7: 0b11001011, 15: (1 << 15) | 3}
def pq(k):
    p, q = [1], [2]
    for _ in range(k - 1):
        L = 4 ** len(p); p, q = p + [L * x for x in q], [L * x for x in p] + [-x for x in q]
    return p, q
k = int(sys.argv[1]); m = 1 << k; h = m // 2; d = m - 1; Q = (1 << d) - 1; f = POLY[d]
v = [1]
for _ in range(2 * Q + 2 * m):
    y = v[-1] << 1
    if y >> d & 1: y ^= f
    v.append(y)
assert v[Q] == 1 and len(set(v[:Q])) == Q and all(v[j] == 1 << j for j in range(d))
kappa = h - 1
p, q = pq(k); print("k", k, "m", m, "d", d, "Q", Q, "p", p, "q", q)
if k <= 3:
    n = 1 << m; top = 1 << d; cols = []
    for j in range(Q):
        for (wa, wb) in (([p[h - 1 - ff] for ff in range(h)], [-q[e] for e in range(h)]), ([q[h - 1 - ff] for ff in range(h)], [p[e] for e in range(h)])):
            col = np.zeros(n, dtype=np.int64)
            for ff in range(h):
                y = v[j + ff]; col += wa[ff] * np.array([1 - 2 * (bin(x & y).count("1") & 1) for x in range(n)])
            for e in range(h):
                y = top | v[j + kappa + e]; col += wb[e] * np.array([1 - 2 * (bin(x & y).count("1") & 1) for x in range(n)])
            cols.append(col)
    X = np.array(cols).T; G = X.T @ X; lev = list(range(-(n - 1), n, 2))
    print("design", X.shape, "Latin", all(sorted(X[:, c].tolist()) == lev for c in range(X.shape[1])), "orthogonal", bool((G - np.diag(np.diag(G)) == 0).all()))
