# The coupling of Lin, Mukerjee and Tang (2009) with the designs of this repository as base.
#   python3 couple.py              builds and checks the designs listed in CASES
#   python3 couple.py 11 out.txt   writes the design for n = 11 (121 runs) to a file
#
# Base: an orthogonal Latin hypercube L with n runs and p columns, in the integer scaling.
# Array: an orthogonal array of strength two with n^2 rows, k columns and the symbols 0, ..., n-1.
# For a prime power n we take the rows (x + c y)_{c in F}, y over all x, y in the field F with n elements: k = n + 1.
# Design: for every column l of L and every pair (c0, c1) of columns of the array (c0 = 2g, c1 = 2g + 1), the two columns
#     n a + b   and   -a + n b,     a_i = L[B[i][c0]][l],   b_i = L[B[i][c1]][l].
# It has n^2 runs and 2 p floor(k/2) columns.  For p = 1 and L the column of levels this is Lemma 4 of the paper.
# Proved in general in lean/mathlib/OLH_couple.lean (couple_isOLH).
import json, os, re, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
DES = os.path.join(HERE, '..', '..', 'designs')

def read_txt(path):
    """blocks of rows of integers; any other line ends a block"""
    designs, cur = [], []
    for line in open(path):
        t = line.strip()
        if t and re.fullmatch(r'[-\d\s,]+', t): cur.append([int(v) for v in t.replace(',', ' ').split()])
        elif cur: designs.append(cur); cur = []
    if cur: designs.append(cur)
    return designs

def is_olh(X):
    n, k = X.shape; lev = np.arange(-(n - 1), n, 2); G = X.T @ X
    return bool(all((np.sort(X[:, j]) == lev).all() for j in range(k)) and not (G - np.diag(np.diag(G))).any())

def base(n):
    """the design of the repository with n runs and the most columns, in the integer scaling"""
    best = None
    def take(rows):
        nonlocal best
        X = np.array(rows, dtype=np.int64)
        if X.shape[0] != n: return
        if n % 2 and X.max() <= (n - 1) // 2: X = 2 * X          # centred levels for odd n
        if is_olh(X) and (best is None or X.shape[1] > best.shape[1]): best = X
    for f in ('designs_many.txt', 'olh11_8.txt', 'olh12_8.txt', 'olh40_38.txt'):
        for rows in read_txt(os.path.join(DES, f)): take(rows)
    for e in json.load(open(os.path.join(DES, 'designs_fc.json'))): take(e['rows'])
    return best

def field(q):
    """addition and multiplication tables of the field with q = p^r elements; elements are 0, ..., q-1 (base p digits)"""
    p = next(d for d in range(2, q + 1) if q % d == 0); r = 0; t = q
    while t > 1: t //= p; r += 1
    assert p ** r == q
    if r == 1:
        a = np.arange(q); return (a[:, None] + a[None, :]) % q, (a[:, None] * a[None, :]) % q
    dig = lambda x: [(x // p ** i) % p for i in range(r)]
    num = lambda d: sum(int(c) * p ** i for i, c in enumerate(d))
    def polymul(u, v, f):
        w = [0] * (2 * r - 1)
        for i, a in enumerate(u):
            for j, b in enumerate(v): w[i + j] = (w[i + j] + a * b) % p
        for i in range(2 * r - 2, r - 1, -1):                    # reduce by the monic polynomial x^r + f
            c = w[i]; w[i] = 0
            for j in range(r): w[i - r + j] = (w[i - r + j] - c * f[j]) % p
        return w[:r]
    for fnum in range(q):                                        # first monic polynomial for which there are no zero divisors
        f = dig(fnum)
        mul = np.array([[num(polymul(dig(x), dig(y), f)) for y in range(q)] for x in range(q)])
        if all(len(set(mul[x, 1:])) == q - 1 and 0 not in mul[x, 1:] for x in range(1, q)): break
    add = np.array([[num([(a + b) % p for a, b in zip(dig(x), dig(y))]) for y in range(q)] for x in range(q)])
    return add, mul

def array(q):
    """orthogonal array of strength two with q^2 rows, q + 1 columns, q symbols"""
    add, mul = field(q)
    B = np.array([[add[x, mul[c, y]] for c in range(q)] + [y] for x in range(q) for y in range(q)])
    for c0 in range(q + 1):
        for c1 in range(c0 + 1, q + 1):
            assert len(set(B[:, c0] * q + B[:, c1])) == q * q
    return B

def couple(L, B):
    n, p = L.shape; k = B.shape[1]; cols = []
    for l in range(p):
        for g in range(k // 2):
            a = L[B[:, 2 * g], l]; b = L[B[:, 2 * g + 1], l]
            cols.append(n * a + b); cols.append(-a + n * b)
    return np.array(cols).T

CASES = (11, 16, 17, 19, 23, 25, 27, 29)
if __name__ == '__main__':
    if len(sys.argv) > 1:
        n = int(sys.argv[1]); X = couple(base(n), array(n)); assert is_olh(X)
        np.savetxt(sys.argv[2], X, fmt='%d'); print('wrote', X.shape, sys.argv[2]); sys.exit()
    for n in CASES:
        L = base(n); B = array(n); X = couple(L, B)
        print('base %d x %d, array %d x %d with %d symbols -> %d runs, %d columns: orthogonal Latin hypercube %s'
              % (L.shape[0], L.shape[1], B.shape[0], B.shape[1], n, X.shape[0], X.shape[1], is_olh(X)))
