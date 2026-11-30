#!/usr/bin/env python3
# Orthogonal Latin hypercubes with n = 2^m runs and n - 2^d columns from weighted Golay sequences.
# Exploratory check, 29 Nov 2026.  Not a proof for general m, not Lean.
#
# V = F_2^d x K, K = GF(2^(m-d)), tau a generator of K*, q = |K| - 1.  chi(eps, y)(delta, xi) = (-1)^(eps.delta + Tr(y xi)).
# M is a 2^d x 2^d matrix of polynomials in z (exponents mod q) with M M^dagger = lambda I, where ^dagger is transpose
# and z -> 1/z.  Column (c, g), g in K*:  sum over blocks b and terms v z^e of M[c][b] of  v * chi(eps_b, g tau^(e + kappa_b)).
# Orthogonal because M M^dagger is scalar; Latin when in each row the weights are 1, 2, ..., 2^(m-1) and the m vectors
# (eps_b, tau^(e + kappa_b)) are linearly independent (Proposition 3 of the paper).
import sys, random, numpy as np
PRIM = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10001001, 8: 0b100011101,
        9: 0b1000010001, 10: 0b10000001001, 15: (1 << 15) | 3, 22: (1 << 22) | 3}
def powers(r):
    q = (1 << r) - 1; e = [1] * q
    for i in range(1, q):
        v = e[i - 1] << 1
        e[i] = v ^ PRIM[r] if v >> r else v
    assert len(set(e)) == q
    return e
def real_pair(m1):                      # weighted Golay pair, m1 a power of two >= 2 (the pair of Theorem 3)
    p, q, h = {0: 1}, {0: 2}, 1
    while 2 * h < m1:
        L = 4 ** h
        p, q = ({**p, **{e + h: L * v for e, v in q.items()}}, {**{e: L * v for e, v in p.items()}, **{e + h: -v for e, v in q.items()}}); h *= 2
    return p, q
def complex_pair(m1):                   # Gaussian integers, m1 = 3 * 2^j:  base (1 + 2i, 4)
    p, q, w, h = {0: 1 + 2j}, {0: 4 + 0j}, 3, 1
    while w < m1:
        L = 2 ** w
        p, q = ({**p, **{e + h: L * v for e, v in q.items()}}, {**{e: L * v for e, v in p.items()}, **{e + h: -v for e, v in q.items()}}); w *= 2; h *= 2
    return p, q
st = lambda c: {-e: complex(v).conjugate() for e, v in c.items()}
ng = lambda c: {e: -v for e, v in c.items()}
def two(x1, x2): return [[x1, x2], [ng(st(x2)), st(x1)]]
def three(x1, x2, x3): return [[x1, x2, x3, {}], [ng(st(x2)), st(x1), {}, x3], [ng(st(x3)), {}, st(x1), ng(x2)], [{}, ng(st(x3)), st(x2), x1]]
def real_form(Mc):                      # a + ib -> [[a, -b], [b, a]]
    D = len(Mc); M = [[{} for _ in range(2 * D)] for _ in range(2 * D)]
    for i in range(D):
        for j in range(D):
            for e, v in Mc[i][j].items():
                a, b = int(round(complex(v).real)), int(round(complex(v).imag))
                if a: M[2 * i][2 * j][e] = a; M[2 * i + 1][2 * j + 1][e] = a
                if b: M[2 * i][2 * j + 1][e] = -b; M[2 * i + 1][2 * j][e] = b
    return M
def is_real(Mc): return all(complex(v).imag == 0 for row in Mc for c in row for v in c.values())
def to_int(Mc): return [[{e: int(round(complex(v).real)) for e, v in c.items()} for c in row] for row in Mc]
def scalar(M, q):
    D = len(M); lam = None
    for i in range(D):
        for j in range(i, D):
            acc = {}
            for b in range(D):
                for e, v in M[i][b].items():
                    for f, u in M[j][b].items(): acc[(e - f) % q] = acc.get((e - f) % q, 0) + v * u
            acc = {e: v for e, v in acc.items() if v}
            if (i != j and acc) or (i == j and set(acc) != {0}): return None
            if i == j: lam = acc[0] if lam is None else (lam if lam == acc[0] else -1)
    return lam
def rank(vs):
    B = []
    for v in vs:
        for b in B: v = min(v, v ^ b)
        if v: B.append(v)
    return len(B)
def latin(M, m, r, kap, pw, q):
    for row in M:
        vs = [(b << r) | pw[(e + kap[b]) % q] for b, c in enumerate(row) for e in c]
        ws = sorted(abs(v) for c in row for v in c.values())
        if ws != [1 << i for i in range(m)] or rank(vs) != m: return False
    return True
def design(M, m, r, kap, pw, q):
    D = len(M); n = 1 << m; xs = np.arange(n, dtype=np.int64); Chi = np.empty((n, D * q), dtype=np.int64)
    for j, f in enumerate([(b << r) | pw[(t + kap[b]) % q] for b in range(D) for t in range(q)]):
        v = xs & f; p = np.zeros(n, dtype=np.int64)
        for bit in range(m): p ^= (v >> bit) & 1
        Chi[:, j] = 1 - 2 * p
    Om = np.zeros((D * q, D * q), dtype=np.int64)
    for c in range(D):
        for b in range(D):
            for e, v in M[c][b].items(): Om[c * q + np.arange(q), b * q + (np.arange(q) + e) % q] += v
    return Chi @ Om.T
def run(name, Mc, m, tries=3000, full=True):
    M = to_int(Mc) if is_real(Mc) else real_form(Mc)
    D = len(M); d = D.bit_length() - 1; r = m - d; pw = powers(r); q = len(pw); n = 1 << m
    lam = scalar(M, q); rng = random.Random(7); good = None; cnt = 0
    for _ in range(tries):
        kap = [0] + [rng.randrange(q) for _ in range(D - 1)]
        if latin(M, m, r, kap, pw, q):
            cnt += 1; good = good or kap
    line = 'm = %2d  n = %8d  columns n - %d  %-32s identity %s  Latin for %d of %d shifts' % (m, n, D, name, lam == (4 ** m - 1) // 3, cnt, tries)
    if good and full:
        X = design(M, m, r, good, pw, q); k = X.shape[1]; lev = np.arange(-(n - 1), n, 2)
        lat = all((np.sort(X[:, j]) == lev).all() for j in range(k)); G = X.T @ X; orth = bool((G - np.diag(np.diag(G)) == 0).all())
        line += '  | full design: Latin %s, orthogonal %s' % (lat, orth)
        if n <= 1024:
            S = n * (n * n - 1) // 3; dist = sorted({int(((X[i] - X[j]) ** 2).sum()) for i in range(n) for j in range(i)})
            line += ', distances %s, bound 2kS/n = %d, 2S = %d' % (dist, 2 * k * S // n, 2 * S)
    print(line, flush=True)
if __name__ == '__main__':
    big = len(sys.argv) > 1
    run('three sequences (2 + 1)', three({0: 1}, {0: 2}, {0: 4}), 3)
    run('complex pair (3)', two(*complex_pair(3)), 3)
    p, q = real_pair(4); run('three sequences (4 + 1)', three(p, q, {0: 16}), 5)
    run('complex pair (6)', two(*complex_pair(6)), 6)
    P, Q = complex_pair(6); run('complex pair (6) + 1', three(P, Q, {0: 64 + 0j}), 7, tries=20000)
    p, q = real_pair(8); run('three sequences (8 + 1)', three(p, q, {0: 256}), 9)
    run('real pair (8) + complex weight', three(p, q, {0: 256 + 512j}), 10, tries=20000)
    if big:
        run('complex pair (12)', two(*complex_pair(12)), 12)
        p, q = real_pair(16); run('three sequences (16 + 1)', three(p, q, {0: 1 << 16}), 17, tries=2000, full=False)
        run('complex pair (24)', two(*complex_pair(24)), 24, tries=2000, full=False)
