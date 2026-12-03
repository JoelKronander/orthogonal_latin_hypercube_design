#!/usr/bin/env python3
"""Designs with n = 2^m runs and n - 4 columns for m = 5, 6, 7, 9, 10, 11, 12: an independent check.

Each design comes from three integer sequences x1, x2, x3 (or from a pair of Gaussian-integer sequences) placed in a
4 x 4 array M of polynomials in z, with exponents modulo q = 2^(m-2) - 1.  Column (c, t) of the design is
    sum over blocks b and terms v z^e of M[c][b]  of  v * chi(b, tau^(e + kappa_b + t)),
where chi(b, y) is the two-level contrast of the vector (b, y) of F_2^2 x GF(2^(m-2)) and tau generates GF(2^(m-2))*.
The program builds the full n x (n - 4) matrix and tests it directly: every column is a permutation of the levels,
X^T X = S I, and every two runs are at squared distance 2kS/n or 2S (the bound of Theorem 5 is attained).
It does not use Proposition 2 of the paper; the three conditions on M are printed for information only.
The paper names these designs in a remark of Section 4.2 and does not use them.

The sequences for m = 7, 10 and 11 and their shifts were found by Gemini; the others are the pair of the rule of
Theorem 3 with one more weight (m = 5, 9) and the Gaussian-integer pair (m = 6, 12).

    python3 check_pow2_n4.py                  checks the seven designs, and that designs/olh128_124_rule.txt
                                              is the design for m = 7
    python3 check_pow2_n4.py --export 7 OUT   writes the design for 2^7 runs to the file OUT

Needs numpy.  Run time about 5 s.
"""
import os, sys
import numpy as np

PRIM = {3: 0b1011, 4: 0b10011, 5: 0b100101, 7: 0b10001001, 8: 0b100011101, 9: 0b1000010001, 10: 0b10000001001}

def field(r):
    q = (1 << r) - 1
    pw = [1] * q
    for i in range(1, q):
        v = pw[i - 1] << 1
        pw[i] = (v ^ PRIM[r]) if (v >> r) else v
    assert len(set(pw)) == q, "the polynomial is not primitive"
    return q, pw

star = lambda x: {-e: complex(v).conjugate() for e, v in x.items()}
neg = lambda x: {e: -v for e, v in x.items()}

def array4(x1, x2, x3):
    Z = {}
    return [[x1, x2, x3, Z], [neg(star(x2)), star(x1), Z, x3], [neg(star(x3)), Z, star(x1), neg(x2)], [Z, neg(star(x3)), star(x2), x1]]

def array2(p, q):
    return [[p, q], [neg(star(q)), star(p)]]

def real_form(M):                      # a + ib becomes the block [[a, -b], [b, a]]; real arrays are returned as integers
    cx = any(complex(v).imag != 0 for row in M for c in row for v in c.values())
    if not cx:
        return [[{e: int(round(complex(v).real)) for e, v in c.items()} for c in row] for row in M]
    D = len(M); R = [[{} for _ in range(2 * D)] for _ in range(2 * D)]
    for i in range(D):
        for j in range(D):
            for e, v in M[i][j].items():
                a, b = int(round(complex(v).real)), int(round(complex(v).imag))
                if a: R[2 * i][2 * j][e] = a; R[2 * i + 1][2 * j + 1][e] = a
                if b: R[2 * i][2 * j + 1][e] = -b; R[2 * i + 1][2 * j][e] = b
    return R

def real_pair(m1):                     # the pair (p, q) of Theorem 3, m1 a power of two
    p, q, h = {0: 1}, {0: 2}, 1
    while 2 * h < m1:
        L = 4 ** h
        p, q = ({**p, **{e + h: L * v for e, v in q.items()}}, {**{e: L * v for e, v in p.items()}, **{e + h: -v for e, v in q.items()}})
        h *= 2
    return p, q

def gauss_pair(m1):                    # Gaussian integers, m1 = 3 * 2^j, start (1 + 2i, 4)
    p, q, w, h = {0: 1 + 2j}, {0: 4 + 0j}, 3, 1
    while w < m1:
        L = 2 ** w
        p, q = ({**p, **{e + h: L * v for e, v in q.items()}}, {**{e: L * v for e, v in p.items()}, **{e + h: -v for e, v in q.items()}})
        w *= 2; h *= 2
    return p, q

def rank2(vs):
    B = []
    for v in vs:
        for b in B: v = min(v, v ^ b)
        if v: B.append(v)
    return len(B)

def conditions(M, m, kap, r, q, pw):
    lam = (4 ** m - 1) // 3
    for i in range(4):
        for j in range(4):
            acc = {}
            for b in range(4):
                for e, v in M[i][b].items():
                    for f, u in M[j][b].items():
                        acc[(e - f) % q] = acc.get((e - f) % q, 0) + v * u
            if {e: v for e, v in acc.items() if v} != ({0: lam} if i == j else {}): return False
    for row in M:
        vs = [(b << r) | pw[(e + kap[b]) % q] for b, c in enumerate(row) for e in c]
        if sorted(abs(v) for c in row for v in c.values()) != [1 << i for i in range(m)] or rank2(vs) != m: return False
    return True

def build(M, m, kap, r, q, pw):
    n = 1 << m; k = 4 * q
    X = np.zeros((n, k), dtype=np.int64)
    for c in range(4):
        for t in range(q):
            for b in range(4):
                for e, v in M[c][b].items():
                    f = (b << r) | pw[(e + kap[b] + t) % q]
                    assert X[f, c * q + t] == 0
                    X[f, c * q + t] = v
    h = 1
    while h < n:                       # Walsh transform: X[x] = sum over f of (-1)^(x . f) C[f]
        X = X.reshape(n // (2 * h), 2, h, k)
        X = np.stack([X[:, 0] + X[:, 1], X[:, 0] - X[:, 1]], axis=1).reshape(n, k)
        h *= 2
    return X

def test(X):
    n, k = X.shape; S = n * (n * n - 1) // 3
    latin = bool((np.sort(X, axis=0) == np.arange(-(n - 1), n, 2)[:, None]).all())
    Xf = X.astype(np.float64)          # exact: every partial sum is an integer below n (n - 1)^2 < 2^53
    G = Xf.T @ Xf
    orth = bool((G == S * np.eye(k)).all()); del G
    R = Xf @ Xf.T; d = np.diag(R).copy(); R *= -2; R += d[:, None]; R += d[None, :]
    lo, hi = 2 * k * S // n, 2 * S
    assert 2 * k * S % n == 0
    c_lo, c_hi = int((R == lo).sum()) // 2, int((R == hi).sum()) // 2
    return latin, orth, c_lo + c_hi == n * (n - 1) // 2 and c_lo > 0 and c_hi > 0, lo, hi

p4, q4 = real_pair(4); p8, q8 = real_pair(8)
CASES = [
    (5,  "pair of Theorem 3 for m = 4, and the weight 16",    array4(p4, q4, {0: 16}),                           [0, 6, 0, 5]),
    (6,  "Gaussian-integer pair",                              array2(*gauss_pair(6)),                            [0, 6, 10, 2]),
    (7,  "(1 - 32z, 2 + 64z^2, 16 + 4z - 8z^2)",               array4({0: 1, 1: -32}, {0: 2, 2: 64}, {0: 16, 1: 4, 2: -8}), [0, 9, 20, 18]),
    (9,  "pair of Theorem 3 for m = 8, and the weight 256",   array4(p8, q8, {0: 256}),                          [0, 3, 114, 106]),
    (10, "three sequences in w = z^51, w^5 = 1",               array4({0: 1, 51: -32, 102: 128, 153: 64}, {0: 2, 51: -512}, {0: 4, 51: 8, 153: -16, 204: 256}), [0, 87, 177, 89]),
    (11, "(128 - 512z + z^2, -32 - 2z^2 - 256z^3 - 16z^4, -8 - 4z^2 + 1024z^3 + 64z^4)",
         array4({0: 128, 1: -512, 2: 1}, {0: -32, 2: -2, 3: -256, 4: -16}, {0: -8, 2: -4, 3: 1024, 4: 64}), [0, 225, 360, 9]),
    (12, "Gaussian-integer pair",                              array2(*gauss_pair(12)),                           [0, 198, 504, 106]),
]

def design(m):
    name, Mc, kap = [c[1:] for c in CASES if c[0] == m][0]
    M = real_form(Mc); assert len(M) == 4
    r = m - 2; q, pw = field(r)
    return name, conditions(M, m, kap, r, q, pw), build(M, m, kap, r, q, pw)

if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--export":
        X = design(int(sys.argv[2]))[2]
        with open(sys.argv[3], "w") as f:
            for row in X: f.write(" ".join(str(int(v)) for v in row) + "\n")
        print("wrote %d runs, %d columns to %s" % (X.shape[0], X.shape[1], sys.argv[3]))
        sys.exit(0)
    good = True
    for m in [c[0] for c in CASES]:
        name, cond, X = design(m); n, k = X.shape
        latin, orth, two, lo, hi = test(X)
        ok = cond and latin and orth and two and k == n - 4
        good = good and ok
        print("%s m = %2d  %4d runs, %4d columns  Latin %s, orthogonal %s, distances only %d and %d: %s, conditions on M: %s   %s"
              % ("ok  " if ok else "FAIL", m, n, k, latin, orth, lo, hi, two, cond, name), flush=True)
    stored = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "designs", "olh128_124_rule.txt")
    Y = np.array([[int(v) for v in line.split()] for line in open(stored) if line.strip()], dtype=np.int64)
    same = Y.shape == (128, 124) and bool((Y == design(7)[2]).all())
    good = good and same
    print("%s designs/olh128_124_rule.txt is the design for m = 7" % ("ok  " if same else "FAIL"))
    print("ALL CHECKS PASS" if good else "SOME CHECK FAILED")
