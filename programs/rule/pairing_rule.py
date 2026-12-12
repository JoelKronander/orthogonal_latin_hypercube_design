#!/usr/bin/env python3
"""The rule of Section 4.2 of the paper in its printed form (pairing), checked for 4, 16 and 256 runs.

Let n = 2^m with m a power of 2, h = m/2, K the field with 2^(m-1) elements, tau a primitive element of
K and L = 2^(m-1) - 1.  The runs are the vectors x = (delta, xi) of F_2 x K, and chi(y) is the contrast
with chi(y)(x) = (-1)^<x, y>.  Put

    C_j = chi(0, tau^j),    D_j = chi(1, tau^(j + h - 1)),    U_j = C_j + 2 D_j,    V_j = 2 C_j - D_j

for j modulo L, and for r = 1, 2, 4, ..., h/2 replace, for all j at once,

    U_j  by  U_j + 4^r V_(j-r),        V_j  by  4^r U_j - V_(j-r).

Theorem 3 (a) says that the n - 2 columns U_j and V_j form an orthogonal Latin hypercube.

The program builds the columns for m = 2, 4 and 8 and checks, with exact integer arithmetic:
1. every column is a permutation of the levels -(n-1), -(n-3), ..., n-1;
2. the columns are mutually orthogonal;
3. every column sums to zero on the n/2 runs with delta = 0 and on the n/2 runs with delta = 1;
4. two runs with the same delta are at squared distance 2S, and two runs with different delta at
   2S(n - 2)/n, the bound of Theorem 4.
For m = 16 (65536 runs) it checks 1 and 2 on a sample of 12 columns.

Lean proves Theorem 3 with the rule in another form, in which the weights are the coefficients of two
polynomials (lean/Theorem3.lean); that form gives other columns (../../designs/olh256_254_rule.txt).
This program is the check of the printed form.  It is a check for these run sizes, not a proof.

    python3 pairing_rule.py            (a few seconds)
"""
import sys

# tau^d = tau^i + ... : primitive polynomials x^d + (lower terms), the lower terms as bits
PRIMITIVE = {1: 0b1, 3: 0b011, 7: 0b0000011, 15: 0b000000000000011}


def powers_of_tau(d):
    """tau^0, tau^1, ..., tau^(2^d - 2) as integers whose bits are the coordinates in 1, tau, ..., tau^(d-1)."""
    low = PRIMITIVE[d]
    pw = [1]
    while True:
        a = pw[-1] << 1
        if a >> d:
            a = (a ^ (1 << d)) ^ low
        if a == 1:
            break
        pw.append(a)
    assert len(pw) == 2 ** d - 1, 'tau is not primitive'
    return pw


def parity(v):
    return bin(v).count('1') & 1


def contrast(m, y):
    """chi(y) as the list of its n values; a run x is an integer with m bits, the first bit is delta."""
    return [1 - 2 * parity(x & y) for x in range(2 ** m)]


def labels(m):
    d = m - 1
    h = m // 2
    pw = powers_of_tau(d)
    L = len(pw)
    c = [pw[j] for j in range(L)]                                   # (0, tau^j)
    dd = [(1 << d) | pw[(j + h - 1) % L] for j in range(L)]          # (1, tau^(j + h - 1))
    return c, dd, L


def column_weights(m, which, j):
    """The column U_j (which = 'U') or V_j ('V') as a dictionary label -> weight, by the pairing steps."""
    c, dd, L = labels(m)
    h = m // 2

    def build(kind, pos, r):
        # the column of the stage before the step r (r = 0: the first columns)
        if r == 0:
            return {c[pos]: 1, dd[pos]: 2} if kind == 'U' else {c[pos]: 2, dd[pos]: -1}
        prev = r // 2
        u = build('U', pos, prev)
        v = build('V', (pos - r) % L, prev)
        out = {}
        if kind == 'U':
            for y, w in u.items():
                out[y] = out.get(y, 0) + w
            for y, w in v.items():
                out[y] = out.get(y, 0) + 4 ** r * w
        else:
            for y, w in u.items():
                out[y] = out.get(y, 0) + 4 ** r * w
            for y, w in v.items():
                out[y] = out.get(y, 0) - w
        return out

    return build(which, j % L, h // 2)


def column(m, weights):
    n = 2 ** m
    col = [0] * n
    for y, w in weights.items():
        ch = contrast(m, y)
        for x in range(n):
            col[x] += w * ch[x]
    return col


def check_full(m):
    n = 2 ** m
    _, _, L = labels(m)
    S = n * (n * n - 1) // 3
    levels = list(range(-(n - 1), n, 2))
    cols = [column(m, column_weights(m, kind, j)) for kind in 'UV' for j in range(L)]
    k = len(cols)
    assert k == n - 2
    ok = True
    # 1. levels
    ok &= all(sorted(col) == levels for col in cols)
    # weights: m labels, magnitudes 1, 2, ..., 2^(m-1)
    for kind in 'UV':
        w = column_weights(m, kind, 0)
        ok &= sorted(abs(v) for v in w.values()) == [2 ** i for i in range(m)]
    # 2. orthogonality
    ok &= all(sum(a * b for a, b in zip(cols[i], cols[j])) == 0 for i in range(k) for j in range(i))
    # 3. the two halves: delta is the first bit of x
    half = n // 2
    ok &= all(sum(col[:half]) == 0 and sum(col[half:]) == 0 for col in cols)
    # 4. distances
    rows = list(zip(*cols))
    same, diff = 2 * S, 2 * S * (n - 2) // n
    for i in range(n):
        for j in range(i):
            d2 = sum((a - b) ** 2 for a, b in zip(rows[i], rows[j]))
            ok &= d2 == (same if (i < half) == (j < half) else diff)
    print(f'{n:6d} runs, {k:6d} columns: levels, orthogonality, the two halves and the two distances '
          f'{2 * S} and {diff}: {"pass" if ok else "FAIL"}')
    return ok


def check_sample(m, count=12):
    n = 2 ** m
    _, _, L = labels(m)
    levels = list(range(-(n - 1), n, 2))
    picks = [('U', 0), ('V', 0), ('U', 1), ('V', 1), ('U', 4), ('V', 4), ('U', 5), ('V', 9),
             ('U', L - 1), ('V', L - 3), ('U', L // 2), ('V', L // 3)][:count]
    cols = [column(m, column_weights(m, kind, j)) for kind, j in picks]
    ok = all(sorted(col) == levels for col in cols)
    ok &= all(sum(a * b for a, b in zip(cols[i], cols[j])) == 0 for i in range(len(cols)) for j in range(i))
    print(f'{n:6d} runs, a sample of {len(cols)} of the {n - 2} columns: levels and orthogonality: '
          f'{"pass" if ok else "FAIL"}')
    return ok


def main():
    ok = all([check_full(2), check_full(4), check_full(8), check_sample(16)])
    print('ALL CHECKS PASS' if ok else 'A CHECK FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
