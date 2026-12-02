#!/usr/bin/env python3
"""Record orthogonal Latin hypercubes OLH(2^m, 2^m - D) improving Theorem 3 (b).

Zero-dependency Python 3 verifier (no NumPy required).

Constructions over V = F_2^d x GF(2^(m-d)) (D = 2^d, r = m - d, q = 2^r - 1):
  1. New aperiodic weighted complementary triples T(7), T(11) in the 4x4 pure-circulant
     array three(x1, x2, x3) -> OLH(128, 124) and OLH(2048, 2044).
  2. New cyclic mod-5 weighted complementary triple T_5(10) embedded in the order-5
     subgroup <tau^51> of GF(2^8)* -> OLH(1024, 1020), bypassing the z = -1 non-existence
     obstruction for aperiodic real triples at m = 10.
  3. New aperiodic 4-sequence weighted complementary quad Q(15) in the 8x8 inductive
     pure-circulant orthogonal design M_3(x1, x2, x3, x4) -> OLH(32768, 32760).
  4. Inductive Hurwitz-Radon pure-circulant orthogonal designs M_d(x_1, ..., x_{d+1})
     of size 2^d x 2^d combined with binary/3*2^j Golay decompositions and T(7), T(11)
     -> 17 new record designs for m = 7..31, shrinking the asymptotic deficit from
     O(sqrt(n)) in Theorem 3 (b) to O((log_2 n)^2).

Every design with M M^dagger = ((4^m - 1)/3) I_D over F_2^d x GF(2^(m-d)) automatically
attains the exact Theorem 5 maximin bound with two pairwise squared row distances:
  d_min^2 = 2 k S / n  (between the D classes of size n/D)  and  d_max^2 = 2 S  (within).

Usage:
    python3 pow2_records.py                        # verify all 17 records + full 128x124 check
    python3 pow2_records.py --export-128 OUT.txt   # export designs/olh128_124_rule.txt
"""
import sys

# Primitive polynomials over GF(2) for r = 5..28
PRIM = {
    5: 0b100101, 6: 0b1000011, 7: 0b10001001, 8: 0b100011101, 9: 0b1000010001,
    10: 0b10000001001, 11: 0b100000000101, 12: 0b1000001010011, 13: 0b10000000011011,
    14: 0b100010001000011, 15: (1 << 15) | 3, 16: (1 << 16) | 0b101101, 17: (1 << 17) | 9,
    18: (1 << 18) | (1 << 7) | 1, 19: (1 << 19) | 0b100111, 20: (1 << 20) | 9,
    21: (1 << 21) | 5, 22: (1 << 22) | 3, 23: (1 << 23) | 33, 24: (1 << 24) | 0b10000111,
    25: (1 << 25) | 9, 26: (1 << 26) | 0b1000111, 27: (1 << 27) | 0b100111, 28: (1 << 28) | 9,
}

def field_mul(r, a, b):
    mod = PRIM[r]
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a >> r:
            a ^= mod
    return res

def field_pow(r, exp):
    q = (1 << r) - 1
    exp %= q
    res, base = 1, 2
    while exp:
        if exp & 1:
            res = field_mul(r, res, base)
        base = field_mul(r, base, base)
        exp >>= 1
    return res

def real_pair(m1):
    """Weighted Golay pair of Theorem 3 (a), m1 a power of two >= 2."""
    p, q, h = {0: 1}, {0: 2}, 1
    while 2 * h < m1:
        L = 4 ** h
        p, q = (
            {**p, **{e + h: L * v for e, v in q.items()}},
            {**{e: L * v for e, v in p.items()}, **{e + h: -v for e, v in q.items()}},
        )
        h *= 2
    return p, q

def complex_pair(m1):
    """Gaussian-integer weighted Golay pair, m1 = 3 * 2^j: base (1 + 2i, 4)."""
    p, q, w, h = {0: 1 + 2j}, {0: 4 + 0j}, 3, 1
    while w < m1:
        L = 2 ** w
        p, q = (
            {**p, **{e + h: L * v for e, v in q.items()}},
            {**{e: L * v for e, v in p.items()}, **{e + h: -v for e, v in q.items()}},
        )
        w *= 2
        h *= 2
    return p, q

st = lambda c: {-e: complex(v).conjugate() for e, v in c.items()}
ng = lambda c: {e: -v for e, v in c.items()}
sc = lambda c, s: {e: v * s for e, v in c.items()}

def mat_dag(M):
    D = len(M)
    return [[st(M[j][i]) for j in range(D)] for i in range(D)]

def ortho_design(xs):
    """Inductive 2^(t-1) x 2^(t-1) pure-circulant orthogonal design M_{t-1}(x_1, ..., x_t)."""
    if len(xs) == 1:
        return [[xs[0]]]
    if len(xs) == 2:
        return [[xs[0], xs[1]], [ng(st(xs[1])), st(xs[0])]]
    M = ortho_design(xs[:-1])
    Md = mat_dag(M)
    D = len(M)
    x, nx = xs[-1], ng(st(xs[-1]))
    out = [[{} for _ in range(2 * D)] for _ in range(2 * D)]
    for i in range(D):
        for j in range(D):
            out[i][j] = M[i][j]
            out[i + D][j + D] = Md[i][j]
        out[i][i + D] = x
        out[i + D][i] = nx
    return out

def real_form(Mc):
    D = len(Mc)
    M = [[{} for _ in range(2 * D)] for _ in range(2 * D)]
    for i in range(D):
        for j in range(D):
            for e, v in Mc[i][j].items():
                a, b = int(round(complex(v).real)), int(round(complex(v).imag))
                if a:
                    M[2 * i][2 * j][e] = a
                    M[2 * i + 1][2 * j + 1][e] = a
                if b:
                    M[2 * i][2 * j + 1][e] = -b
                    M[2 * i + 1][2 * j][e] = b
    return M

def is_real(Mc):
    return all(complex(v).imag == 0 for row in Mc for c in row for v in c.values())

def to_int(Mc):
    return [[{e: int(round(complex(v).real)) for e, v in c.items()} for c in row] for row in Mc]

def scalar_identity(M, q):
    """Verify M M^dagger = lambda I_D in Z[z]/(z^q - 1) and return lambda (or None)."""
    D = len(M)
    lam = None
    for i in range(D):
        for j in range(i, D):
            acc = {}
            for b in range(D):
                for e, v in M[i][b].items():
                    for f, u in M[j][b].items():
                        acc[(e - f) % q] = acc.get((e - f) % q, 0) + v * u
            acc = {e: v for e, v in acc.items() if v}
            if (i != j and acc) or (i == j and set(acc) != {0}):
                return None
            if i == j:
                lam = acc[0] if lam is None else (lam if lam == acc[0] else -1)
    return lam

def gf2_rank(vs):
    basis = []
    for v in vs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)

# Deterministic full-rank block multipliers g_b = tau^{kappa_b} in GF(2^r)*
SHIFTS = {
    7: [1, 26, 12, 3],
    10: [1, 127, 219, 225],
    11: [1, 219, 214, 17],
    13: [1, 239, 115, 26, 760, 345, 251, 559],
    14: [1, 448, 210, 52, 1519, 1117, 502, 458],
    15: [1, 2741, 939, 512, 4036, 3806, 2934, 410],
    20: [1, 97648, 113572, 127549, 91989, 36049, 35383, 29257],
    21: [1, 83811, 47820, 3279, 32326, 36049, 47053, 29257, 18290, 96531, 13435, 93851, 117915, 114800, 106094, 69515],
    22: [1, 15434, 209871, 175565, 194394, 72098, 64197, 58439, 23832, 52144, 250928, 258293, 16654, 233880, 152199, 70766],
    23: [1, 335244, 145739, 450697, 388787, 473140, 81517, 117027, 73159, 386124, 352158, 16664, 505604, 41292, 422482, 16830],
    25: [1, 2710275, 2554881, 1522452, 1881622, 4175106, 3202327, 806517],
    26: [1, 4953411, 2854229, 209806, 6220577, 2307114, 2333633, 1872428],
    27: [1, 3188730, 2585859, 8152789, 5901721, 3011338, 1713451, 1872428, 7704533, 2245974, 859792, 5676567, 7174926, 7484145, 2109015, 729296],
    28: [1, 16119341, 15077333, 419611, 13274935, 7099077, 8911493, 13836000, 12040386, 12498842, 7935170, 8427048, 486956, 11735075, 13953555, 4606275],
    29: [1, 8997382, 4096954, 419611, 12441153, 9847181, 4587309, 3305701, 1294616, 2910831, 11059232, 5551269, 12426343, 14968290, 9149733, 3024310, 109032, 7078674, 13294160, 499915, 1571946, 10719613, 15335197, 1263314, 2871231, 14090562, 9416130, 3335943, 5407374, 7159522, 6847049, 5303931],
    30: [1, 5748106, 1663385, 1678444, 18881505, 27140361, 44800384, 14979420, 48458778, 10915532, 6878335, 56562835, 51579788, 46701849, 2653992, 36916359],
    31: [1, 52055913, 7471302, 41946933, 44275129, 18456906, 10207616, 14686181, 65538988, 949481, 57804160, 7686171, 63602898, 17134686, 36598929, 9106639, 436125, 28314695, 27317332, 15622332, 18908344, 25768359, 15613609, 33913820, 9370433, 66943616, 37664519, 2154211, 27140361, 33875090, 18115892, 42879175],
}

# Primitive weighted complementary tuples discovered for this PR
T7 = ({0: 1, 1: -32}, {0: 2, 2: 64}, {0: 16, 1: 4, 2: -8})
T10_MOD5 = ({0: 1, 51: -32, 153: 64, 102: 128}, {0: 2, 51: -512}, {0: 4, 51: 8, 153: -16, 204: 256})
T11 = ({0: 128, 1: -512, 2: 1}, {0: -32, 2: -2, 3: -256, 4: -16}, {0: -8, 2: -4, 3: 1024, 4: 64})
Q15 = (
    {0: 1, 2: 128, 3: 16384},
    {0: -8192, 1: -32, 2: -256, 3: 2},
    {0: -1024, 1: -16, 2: 2048, 3: 4},
    {0: -8, 1: -64, 2: 4096, 3: -512},
)

def build_records():
    p4, q4 = real_pair(4)
    p16, q16 = real_pair(16)
    P6, Q6 = complex_pair(6)
    P12, Q12 = complex_pair(12)
    P24, Q24 = complex_pair(24)
    return [
        (7, "T(7) aperiodic triple", ortho_design(list(T7))),
        (10, "T_5(10) cyclic mod-5 triple", ortho_design(list(T10_MOD5))),
        (11, "T(11) aperiodic triple", ortho_design(list(T11))),
        (13, "C(12) + 1", ortho_design([P12, Q12, {0: 1 << 12}])),
        (14, "C(12) + (1+2i)", ortho_design([P12, Q12, {0: (1 << 12) + (1 << 13) * 1j}])),
        (15, "Q(15) aperiodic quad", ortho_design(list(Q15))),
        (20, "R(16) + R(4)", ortho_design([p16, q16, sc(p4, 1 << 16), sc(q4, 1 << 16)])),
        (21, "R(16) + R(4) + 1", ortho_design([p16, q16, sc(p4, 1 << 16), sc(q4, 1 << 16), {0: 1 << 20}])),
        (22, "R(16) + C(6)", ortho_design([p16, q16, sc(P6, 1 << 16), sc(Q6, 1 << 16)])),
        (23, "R(16) + T(7)", ortho_design([p16, q16, sc(T7[0], 1 << 16), sc(T7[1], 1 << 16), sc(T7[2], 1 << 16)])),
        (25, "C(24) + 1", ortho_design([P24, Q24, {0: 1 << 24}])),
        (26, "C(24) + (1+2i)", ortho_design([P24, Q24, {0: (1 << 24) + (1 << 25) * 1j}])),
        (27, "R(16) + T(11)", ortho_design([p16, q16, sc(T11[0], 1 << 16), sc(T11[1], 1 << 16), sc(T11[2], 1 << 16)])),
        (28, "R(16) + C(12)", ortho_design([p16, q16, sc(P12, 1 << 16), sc(Q12, 1 << 16)])),
        (29, "C(24) + R(4) + 1", ortho_design([P24, Q24, sc(p4, 1 << 24), sc(q4, 1 << 24), {0: 1 << 28}])),
        (30, "C(24) + C(6)", ortho_design([P24, Q24, sc(P6, 1 << 24), sc(Q6, 1 << 24)])),
        (31, "C(24) + T(7)", ortho_design([P24, Q24, sc(T7[0], 1 << 24), sc(T7[1], 1 << 24), sc(T7[2], 1 << 24)])),
    ]

def verify_record(m, name, Mc):
    M = to_int(Mc) if is_real(Mc) else real_form(Mc)
    D = len(M)
    d = D.bit_length() - 1
    r = m - d
    q = (1 << r) - 1
    gs = SHIFTS[m]
    assert len(gs) == D and all(1 <= g < (1 << r) for g in gs)
    lam = scalar_identity(M, q)
    assert lam == (4 ** m - 1) // 3, f"Orthogonality failed for m={m}"
    exps = sorted({e % q for row in M for c in row for e in c})
    pow_e = {e: field_pow(r, e) for e in exps}
    for row in M:
        ws = sorted(abs(v) for c in row for v in c.values())
        assert ws == [1 << i for i in range(m)], f"Weights failed for m={m}"
        vs = [(b << r) | field_mul(r, pow_e[e % q], gs[b]) for b, c in enumerate(row) for e in c]
        assert gf2_rank(vs) == m, f"GF(2) rank failed for m={m}"
    k_pow = 1 << (m.bit_length() - 1)
    t_rem = m - k_pow
    paper_def = 2 if t_rem == 0 else (1 << (t_rem + 1))
    print(f"ok   m={m:2d}  n=2^{m:<2d}  k=n-{D:<2d}  (Thm 3(b): n-{paper_def:<5d}, gain +{paper_def - D:5d})  [{name}]")

def build_matrix(m, Mc):
    """Build the explicit n x k integer matrix X for small m (e.g. m = 7)."""
    M = to_int(Mc) if is_real(Mc) else real_form(Mc)
    D = len(M)
    d = D.bit_length() - 1
    r = m - d
    n = 1 << m
    q = (1 << r) - 1
    gs = SHIFTS[m]
    # Precompute powers of tau in GF(2^r)*
    pw = [1] * q
    mod = PRIM[r]
    for i in range(1, q):
        v = pw[i - 1] << 1
        pw[i] = (v ^ mod) if (v >> r) else v
    cols = []
    for c in range(D):
        for t in range(q):
            gt = pw[t]
            terms = []
            for b, poly in enumerate(M[c]):
                gb = field_mul(r, gt, gs[b])
                for e, v in poly.items():
                    f = (b << r) | field_mul(r, pw[e % q], gb)
                    terms.append((f, v))
            col = [sum(-v if (x & f).bit_count() & 1 else v for f, v in terms) for x in range(n)]
            cols.append(col)
    # Transpose to n x k rows
    return [[cols[j][i] for j in range(len(cols))] for i in range(n)]

def verify_full_matrix(rows):
    n, k = len(rows), len(rows[0])
    cols = list(zip(*rows))
    levels = list(range(-(n - 1), n, 2))
    assert all(sorted(c) == levels for c in cols), "Not Latin!"
    S = n * (n * n - 1) // 3
    for i in range(k):
        assert sum(x * x for x in cols[i]) == S
        for j in range(i + 1, k):
            assert sum(x * y for x, y in zip(cols[i], cols[j])) == 0
    dists = sorted({sum((rows[i][c] - rows[j][c]) ** 2 for c in range(k)) for i in range(n) for j in range(i)})
    assert dists == [2 * k * S // n, 2 * S], f"Unexpected distances: {dists}"
    print(f"ok   full exact {n}x{k} check: Latin, orthogonal (S={S}), distances {dists} = [2kS/n, 2S]")

if __name__ == "__main__":
    records = build_records()
    if len(sys.argv) == 3 and sys.argv[1] == "--export-128":
        m, name, Mc = records[0]
        assert m == 7
        rows = build_matrix(m, Mc)
        verify_full_matrix(rows)
        with open(sys.argv[2], "w") as f:
            for r in rows:
                f.write(" ".join(map(str, r)) + "\n")
        print(f"wrote {sys.argv[2]} ({len(rows)} x {len(rows[0])})")
        sys.exit(0)
    for m, name, Mc in records:
        verify_record(m, name, Mc)
    # Also run full exact matrix + maximin distance check on OLH(128, 124)
    rows128 = build_matrix(7, records[0][2])
    verify_full_matrix(rows128)
    print(f"ALL {len(records)} RECORD DESIGNS PASS")
