# The explicit rule of Theorem 3 (a).  n = 2^m, m = 2^k.  K = F_2[t]/(f), f irreducible of degree m-1, tau = t.
#   p, q: polynomials of degree m/2 - 1 with coefficients +-2^i:  (p,q) = (1,2);  (p,q) <- (p + L z^h q, L p - z^h q),
#         L = 2^(2h), h = 1, 2, 4, ..., m/4.
#   For g in K*:  u(g) = sum_e [ p_e chi(0, g tau^-e) - q_e chi(1, g tau^e) ]
#                 v(g) = sum_e [ q_e chi(0, g tau^-e) + p_e chi(1, g tau^e) ]
#   chi(eps, y)(delta, x) = (-1)^(eps*delta + <x,y>),  <,> the dot product of coordinate vectors.
#   The fields: IRR[d] is f for degree d; for 256 runs tau^7 = tau^6 + tau^3 + tau + 1 (the choice of tau changes the
#   design, not the theorem: see sanity256.py).
#   python3 rule.py 4 [out.txt]   builds and checks the design with 16 runs (8: 256 runs) and, with a second
#   argument, writes it as a text file of rows; python3 rule.py 16 checks 65536 runs in the sparse form.
import sys
import numpy as np
IRR = {1: 0b11, 3: 0b1011, 7: 0b11001011, 15: (1 << 15) | 0b11, 31: (1 << 31) | 0b1001, 63: (1 << 63) | 0b11}
def pq(m):
    p, q, h = [1], [2], 1
    while 2 * h < m:
        L = 1 << (2 * h)
        p, q = p + [L * x for x in q], [L * x for x in p] + [-x for x in q]
        h *= 2
    return p, q
class GF:
    def __init__(s, d): s.d = d; s.f = IRR[d]; s.mask = (1 << d) - 1
    def mul(s, a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> s.d & 1: a ^= s.f
        return r
    def pow(s, a, e):
        r = 1
        while e:
            if e & 1: r = s.mul(r, a)
            a = s.mul(a, a); e >>= 1
        return r
    def inv(s, a): return s.pow(a, (1 << s.d) - 2)
def rank(vs):
    basis = []
    for v in vs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)
def types(m):
    """the two column types for g = 1: lists of (functional, weight), functional = eps << (m-1) | y"""
    K = GF(m - 1); tau = 2; top = 1 << (m - 1); p, q = pq(m); ti = K.inv(tau)
    t1 = [(K.pow(ti, e), p[e]) for e in range(m // 2)] + [(top | K.pow(tau, e), -q[e]) for e in range(m // 2)]
    t2 = [(K.pow(ti, e), q[e]) for e in range(m // 2)] + [(top | K.pow(tau, e), p[e]) for e in range(m // 2)]
    return K, t1, t2
if __name__ == "__main__":
    m = int(sys.argv[1]); n = 1 << m
    K, t1, t2 = types(m); top = 1 << (m - 1)
    p, q = pq(m); print("m =", m, " p =", p if m <= 16 else "...", " q =", q if m <= 16 else "...")
    print("weights are 1, 2, ..., 2^(m-1):", sorted(abs(x) for x in p + q) == [1 << i for i in range(m)],
          "  supports independent:", rank([f for f, w in t1]) == m, rank([f for f, w in t2]) == m)
    if m <= 8:
        xs = np.arange(n); cols = []
        for t in (t1, t2):
            for g in range(1, 1 << (m - 1)):
                col = np.zeros(n, dtype=np.int64)
                for f, w in t:
                    y = (f & top) | K.mul(f & (top - 1), g)
                    par = np.array([bin(int(x) & y).count("1") & 1 for x in xs]); col += w * (1 - 2 * par)
                cols.append(col)
        X = np.array(cols).T; G = X.T @ X; lev = list(range(-(n - 1), n, 2))
        print("design", X.shape, " Latin:", all(sorted(X[:, j].tolist()) == lev for j in range(X.shape[1])),
              " orthogonal:", bool((G - np.diag(np.diag(G)) == 0).all()))
        np.save(f"rule{n}.npy", X)
        if len(sys.argv) > 2:
            with open(sys.argv[2], 'w') as out:
                for row in X.tolist(): out.write(' '.join(str(v) for v in row) + '\n')
            print("written", sys.argv[2])
    elif m == 16:
        # check R^T R = N I in the sparse domain: R has 16 non-zeros per column
        from collections import defaultdict
        rows = defaultdict(list); col = 0; Nn = (4 ** m - 1) // 3
        for bt, t in enumerate((t1, t2)):
            for g in range(1, 1 << (m - 1)):
                for f, w in t:
                    rows[(f & top) | K.mul(f & (top - 1), g)].append((col, w))
                col += 1
        acc = defaultdict(int)
        for y, lst in rows.items():
            for i in range(len(lst)):
                for j in range(i + 1, len(lst)):
                    a, b = lst[i], lst[j]; acc[(min(a[0], b[0]), max(a[0], b[0]))] += a[1] * b[1]
        print("columns", col, " functionals used", len(rows), " non-zeros per functional:", sorted(set(len(v) for v in rows.values())),
              " pairs of columns sharing a functional:", len(acc), " all inner products zero:", all(v == 0 for v in acc.values()))
