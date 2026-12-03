#!/usr/bin/env python3
"""Weighted complementary triples giving OLH(2^m, 2^m - 4) for m = 7, 10, 11 (Theorem 3 (d)).

Zero-dependency Python 3 verifier (no NumPy required).

Constructions in the 4x4 pure-circulant array three(x1, x2, x3) over V = F_2^2 x GF(2^(m-2)):
  - m = 7  (128 runs, 124 columns):  aperiodic triple T(7)
  - m = 10 (1024 runs, 1020 columns): cyclic mod-5 triple T_5(10) in <tau^51> of GF(2^8)*
  - m = 11 (2048 runs, 2044 columns): aperiodic triple T(11)

Every design with M M^dagger = ((4^m - 1)/3) I_4 over F_2^2 x GF(2^(m-2)) attains the exact
Theorem 5 maximin bound with two pairwise squared row distances: 2kS/n and 2S.

Usage:
    python3 pow2_records.py                        # verify m = 7, 10, 11 + full 128x124 check
    python3 pow2_records.py --export-128 OUT.txt   # export designs/olh128_124_rule.txt
"""
import sys

# Primitive polynomials over GF(2) for r = m - 2 in {5, 8, 9}
PRIM = {5: 0b100101, 8: 0b100011101, 9: 0b1000010001}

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

st = lambda c: {-e: v for e, v in c.items()}
ng = lambda c: {e: -v for e, v in c.items()}

def three(x1, x2, x3):
    """4x4 pure-circulant orthogonal array in three polynomials (x1, x2, x3)."""
    return [
        [x1, x2, x3, {}],
        [ng(st(x2)), st(x1), {}, x3],
        [ng(st(x3)), {}, st(x1), ng(x2)],
        [{}, ng(st(x3)), st(x2), x1],
    ]

def scalar_identity(M, q):
    """Verify M M^dagger = lambda I_4 in Z[z]/(z^q - 1) and return lambda (or None)."""
    lam = None
    for i in range(4):
        for j in range(i, 4):
            acc = {}
            for b in range(4):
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

# Deterministic full-rank block multipliers g_b = tau^{kappa_b} in GF(2^(m-2))*
SHIFTS = {
    7: [1, 26, 12, 3],       # kappa = [0, 9, 20, 18]
    10: [1, 127, 219, 225],  # kappa = [0, 87, 177, 89]
    11: [1, 219, 214, 17],   # kappa = [0, 225, 360, 9]
}

T7 = ({0: 1, 1: -32}, {0: 2, 2: 64}, {0: 16, 1: 4, 2: -8})
T10_MOD5 = ({0: 1, 51: -32, 153: 64, 102: 128}, {0: 2, 51: -512}, {0: 4, 51: 8, 153: -16, 204: 256})
T11 = ({0: 128, 1: -512, 2: 1}, {0: -32, 2: -2, 3: -256, 4: -16}, {0: -8, 2: -4, 3: 1024, 4: 64})

RECORDS = [
    (7, "T(7) aperiodic triple", three(*T7)),
    (10, "T_5(10) cyclic mod-5 triple", three(*T10_MOD5)),
    (11, "T(11) aperiodic triple", three(*T11)),
]

def verify_record(m, name, M):
    r = m - 2
    q = (1 << r) - 1
    gs = SHIFTS[m]
    assert len(gs) == 4 and all(1 <= g < (1 << r) for g in gs)
    lam = scalar_identity(M, q)
    assert lam == (4 ** m - 1) // 3, f"Orthogonality failed for m={m}"
    exps = sorted({e % q for row in M for c in row for e in c})
    pow_e = {e: field_pow(r, e) for e in exps}
    for row in M:
        ws = sorted(abs(v) for c in row for v in c.values())
        assert ws == [1 << i for i in range(m)], f"Weights failed for m={m}"
        vs = [(b << r) | field_mul(r, pow_e[e % q], gs[b]) for b, c in enumerate(row) for e in c]
        assert gf2_rank(vs) == m, f"GF(2) rank failed for m={m}"
    print(f"ok   m={m:2d}  n={1 << m:4d}  k={(1 << m) - 4:4d} (n - 4)  [{name}]")

def build_matrix(m, M):
    """Build the explicit n x (n - 4) integer matrix X for small m (e.g. m = 7)."""
    r = m - 2
    n = 1 << m
    q = (1 << r) - 1
    gs = SHIFTS[m]
    pw = [1] * q
    mod = PRIM[r]
    for i in range(1, q):
        v = pw[i - 1] << 1
        pw[i] = (v ^ mod) if (v >> r) else v
    cols = []
    for c in range(4):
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
    if len(sys.argv) == 3 and sys.argv[1] == "--export-128":
        m, name, M = RECORDS[0]
        assert m == 7
        rows = build_matrix(m, M)
        verify_full_matrix(rows)
        with open(sys.argv[2], "w") as f:
            for r in rows:
                f.write(" ".join(map(str, r)) + "\n")
        print(f"wrote {sys.argv[2]} ({len(rows)} x {len(rows[0])})")
        sys.exit(0)
    for m, name, M in RECORDS:
        verify_record(m, name, M)
    rows128 = build_matrix(7, RECORDS[0][2])
    verify_full_matrix(rows128)
    print(f"ALL {len(RECORDS)} DESIGNS PASS")
