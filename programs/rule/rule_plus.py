# The rule with t more factors: n = 2^(2^k + t) runs, n - 2^(t+1) columns.
# Not in the paper.  The construction of lean/Theorem3/Plus.lean (in the repository until commit bb6919f), definition by
# definition (ruleSys, rv, negl, up1, up2, stepG, iterPD).
#
#   python3 rule_plus.py K T            builds the design and checks it (Latin, orthogonal, the adjoint pair)
#   python3 rule_plus.py K T out.txt    also writes the design, one run per line
#
# A functional is a list of bits y; chi(y)(x) = (-1)^<y,x>.  A column is a list of (weight, functional) and stands
# for the sum of weight * chi(functional).  A marked column is (column, one of its functionals).
#   m = 2^k, h = m/2, d = m - 1, Q = 2^d - 1.  v(j) = t^j in F_2[t]/(f) as bits (v(j) = e_j for j < d);
#   kappa with v(kappa+1) + v(kappa) = v(h).
#   spec(A, B, j) = [(w, 0 :: v(j + (h-1-i))) for (w, i) in A] ++ [(w, 1 :: v(j + kappa + e)) for (w, e) in B]
#   ruleSys(A, B, e1, e2) = [(spec(A, -B, j), 1 :: v(j + kappa + e1)) : j < Q] ++ [(spec(B, A, j), 0 :: v(j + (h-1-e2))) : j < Q]
#   P = ruleSys(p, q, h-1, 0),  D = ruleSys(p, q reversed, 0, h-1).
#   One more factor, C = 2^(number of factors so far), the new bit written first:
#     up1(C, (s, r)) = ([(w, 0 :: y) for (w, y) in s] ++ [(C, 1 :: r)],  0 :: r)
#     up2(C, (s, r)) = ([(C, 0 :: r)] ++ [(w, 1 :: y) for (w, y) in s],  1 :: r)
#     (P, D) -> (up1(C, P) ++ up2(-C, D),  up1(-C, D) ++ up2(C, P)).
# The design has the columns of P after T steps; its runs are the bit vectors of length m + T in the order of
# `allBits` (the first bit is the most significant).
import sys
import numpy as np
POLY = {3: 0b1011, 7: 0b10000011, 15: (1 << 15) | 3}
def weights(k):
    p, q = [1], [2]
    for _ in range(k - 1):
        L = 4 ** len(p); p, q = p + [L * x for x in q], [L * x for x in p] + [-x for x in q]
    return p, q
def field(d):
    f = POLY[d]; Q = (1 << d) - 1; pw = [1]
    for _ in range(Q - 1):
        y = pw[-1] << 1
        if y >> d & 1: y ^= f
        pw.append(y)
    assert len(set(pw)) == Q and all(pw[j] == 1 << j for j in range(d))
    return Q, lambda j: tuple(pw[j % Q] >> i & 1 for i in range(d))      # v(j): bit i is the coefficient of t^i
def pair(k):
    m = 1 << k; h = m // 2; d = m - 1; Q, v = field(d); p, q = weights(k)
    xor = lambda a, b: tuple(x ^ y for x, y in zip(a, b))
    kappa = next(a for a in range(Q) if xor(v(a + 1), v(a)) == v(h))
    A = [(w, i) for i, w in enumerate(p)]; B = [(w, e) for e, w in enumerate(q)]
    negl = lambda X: [(-w, e) for w, e in X]
    rv = lambda X: [(w, h - 1 - e) for w, e in X]
    spec = lambda X, Y, j: [(w, (0,) + v(j + (h - 1 - i))) for w, i in X] + [(w, (1,) + v(j + kappa + e)) for w, e in Y]
    def rule_sys(X, Y, e1, e2):
        return ([(spec(X, negl(Y), j), (1,) + v(j + kappa + e1)) for j in range(Q)]
                + [(spec(Y, X, j), (0,) + v(j + (h - 1 - e2))) for j in range(Q)])
    return m, rule_sys(A, B, h - 1, 0), rule_sys(A, rv(B), 0, h - 1)
def up1(C, c): return ([(w, (0,) + y) for w, y in c[0]] + [(C, (1,) + c[1])], (0,) + c[1])
def up2(C, c): return ([(C, (0,) + c[1])] + [(w, (1,) + y) for w, y in c[0]], (1,) + c[1])
def step(m, P, D):
    C = 2 ** m
    return [up1(C, c) for c in P] + [up2(-C, c) for c in D], [up1(-C, c) for c in D] + [up2(C, c) for c in P]
def coef(s, y): return sum(w for w, z in s if z == y)
def ip(s, s2):
    t = {}
    for w, y in s2: t[y] = t.get(y, 0) + w
    return sum(w * t.get(y, 0) for w, y in s)
def rank(vs):
    B = []
    for x in vs:
        for b in B: x = min(x, x ^ b)
        if x: B.append(x)
    return len(B)
def to_int(y):
    x = 0
    for b in y: x = x << 1 | b
    return x
def good(m, P):
    """the conditions of GoodSys: weights, independent functionals, the mark is in the column, different marks,
    orthogonal coefficient vectors"""
    for s, r in P:
        if sorted(abs(w) for w, y in s) != [1 << i for i in range(m)]: return False
        if rank([to_int(y) for w, y in s]) != m or r not in [y for w, y in s]: return False
    if len({r for s, r in P}) != len(P): return False
    index = {}
    for c, (s, r) in enumerate(P):
        for w, y in s: index.setdefault(y, []).append((c, w))
    G = {}
    for lst in index.values():
        for c, w in lst:
            for c2, w2 in lst:
                if c < c2: G[c, c2] = G.get((c, c2), 0) + w * w2
    return all(x == 0 for x in G.values())
def adjoint(P, D):
    cp = [dict() for _ in P]
    for i, (s, r) in enumerate(P):
        for w, y in s: cp[i][y] = cp[i].get(y, 0) + w
    cd = [dict() for _ in D]
    for i, (s, r) in enumerate(D):
        for w, y in s: cd[i][y] = cd[i].get(y, 0) + w
    return all(cp[i].get(D[j][1], 0) == cd[j].get(P[i][1], 0) for i in range(len(P)) for j in range(len(D)))
def design(m, P):
    n = 1 << m; xs = np.arange(n, dtype=np.int64); par = np.array([bin(i).count("1") & 1 for i in range(1 << 16)], dtype=np.int64)
    cache = {}; X = np.zeros((n, len(P)), dtype=np.int64)
    for c, (s, r) in enumerate(P):
        for w, y in s:
            if y not in cache:
                z = xs & to_int(y); cache[y] = 1 - 2 * (par[z & 0xffff] ^ par[z >> 16])
            X[:, c] += w * cache[y]
    return X
if __name__ == "__main__":
    k, t = int(sys.argv[1]), int(sys.argv[2])
    m, P, D = pair(k)
    print("k =", k, " base:", 1 << m, "runs,", len(P), "columns;  good:", good(m, P), good(m, D),
          " adjoint:", adjoint(P, D) if len(P) <= 300 else "(not checked at this size)")
    for _ in range(t):
        P, D = step(m, P, D); m += 1
        small = len(P) <= 300
        print("  one more factor:", 1 << m, "runs,", len(P), "columns;  good:", good(m, P), good(m, D),
              " adjoint:", adjoint(P, D) if small else "(not checked at this size)")
    n = 1 << m
    if n <= 2048:
        X = design(m, P); lev = np.arange(-(n - 1), n, 2); G = X.T @ X
        print("design", X.shape, " Latin:", all((np.sort(X[:, c]) == lev).all() for c in range(X.shape[1])),
              " orthogonal:", bool((G - np.diag(np.diag(G)) == 0).all()))
        if len(sys.argv) > 3:
            with open(sys.argv[3], "w") as fh:
                for row in X: fh.write(" ".join(str(int(x)) for x in row) + "\n")
            print("written to", sys.argv[3])
