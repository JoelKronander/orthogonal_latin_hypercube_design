"""Checks the statement of Theorem 5 (`theorem5` in lean/Theorem5.lean) on the designs with n runs and n - 2
columns in ../../designs: every run has squared length (n - 2) A with A = (n^2 - 1)/3; the runs split
into two halves on which every column sums to zero; two runs of the same half have inner product -2A
and two runs of different halves are orthogonal.  The theorem assumes that A is squarefree; the design
with 28 runs (A = 261 = 9 * 29) is outside it and is checked all the same.
At the end the program checks the array with four rows and two columns of the remark "What the proofs use"
(Section 5 of the paper): without the squarefree condition the conclusion can fail.  It also checks the
example of the remark at the end of Section 5: on the design with 52 runs, the first-order model fits the
response x_1 x_2 - x_1 x_25 exactly.

    python3 check_designs.py
"""
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs'))
from designs import all_designs

def squarefree(a):
    p = 2
    while p * p <= a:
        if a % (p * p) == 0: return False
        p += 1
    return True

def check(name, X):
    n, k = len(X), len(X[0])
    if k != n - 2: return
    levels = list(range(-(n - 1), n, 2))
    assert all(sorted(r[l] for r in X) == levels for l in range(k)), 'not a Latin hypercube'
    A = (n * n - 1) // 3
    for a in range(k):
        for b in range(a, k):
            assert sum(r[a] * r[b] for r in X) == (n * A if a == b else 0), 'columns not orthogonal'
    G = [[sum(a * b for a, b in zip(X[i], X[j])) for j in range(n)] for i in range(n)]
    e = [1 if (i == 0 or G[0][i] != 0) else -1 for i in range(n)]
    lengths = all(G[i][i] == (n - 2) * A for i in range(n))
    gram = all(G[i][j] == (-2 * A if e[i] == e[j] else 0) for i in range(n) for j in range(n) if i != j)
    halves = sum(e) == 0 and all(sum(e[i] * X[i][l] for i in range(n)) == 0 for l in range(k))
    print('%-22s n = %3d  A = %5d  squarefree: %-5s  lengths: %s  inner products: %s  two halves: %s'
          % (name, n, A, squarefree(A), lengths, gram, halves))
    assert lengths and gram and halves

for name, X in all_designs():
    check(name, X)

# An example that the paper printed until 12 December 2026: the proof of Proposition 3 uses four properties, and
# Theorem 5 needs in addition that S/n is squarefree.  This array has the four properties, S/n = 9 is not
# squarefree, and its rows have unequal lengths.
X = [[5, 1], [-3, 3], [-1, -5], [-1, 1]]
n, k = len(X), len(X[0])
cols = list(zip(*X))
S = sum(v * v for v in cols[0])
assert all(v % 2 for r in X for v in r), 'entries not odd'
assert all(sum(c) == 0 and sum(v * v for v in c) == S for c in cols) and sum(a * b for a, b in zip(*cols)) == 0
assert k % 2 == 0 and k == n - 2 and S % n == 0 and (S // n) % 2 == 1 and not squarefree(S // n)
lengths = [sum(v * v for v in r) for r in X]
assert (S, S // n, lengths) == (36, 9, [26, 18, 26, 2])
# it is the second case of Proposition 3: S/n = d h^2 with d = 1, h = 3, and z = (1, 3, 1, -5)
d, h, z = 1, 3, [1, 3, 1, -5]
G = [[sum(a * b for a, b in zip(X[i], X[j])) for j in range(n)] for i in range(n)]
assert sum(z) == 0 and sum(v * v for v in z) == n * h * h and all(sum(zi * r[l] for zi, r in zip(z, X)) == 0 for l in range(k))
assert all(G[i][j] == (S if i == j else 0) - S // n - d * z[i] * z[j] for i in range(n) for j in range(n))
dist = min(G[i][i] + G[j][j] - 2 * G[i][j] for i in range(n) for j in range(i))
assert dist == 2 * S - d * (2 * h + 2) ** 2 == 8 < 2 * k * S // n
print('the array with rows (5,1), (-3,3), (-1,-5), (-1,1): S = %d, S/n = %d, squared lengths of the rows %s, '
      'smallest squared distance %d against 2kS/n = %d' % (S, S // n, lengths, dist, 2 * k * S // n))

# The remark at the end of Section 5.  On the design with 52 runs and 50 columns (factors numbered from 1 in
# the order of the file) the response y = x_1 x_2 - x_1 x_25 is fitted exactly by the first-order model.
# The columns are orthogonal with squared length S and sum to zero, so the least-squares fit has the
# intercept mean(y) and the coefficients (x_a . y)/S; the fitted values are compared in exact arithmetic.
from fractions import Fraction
X = dict(all_designs())['olh52_50']
n, k = len(X), len(X[0])
S = sum(r[0] * r[0] for r in X)
assert (n, k, S) == (52, 50, 46852)
y = [r[0] * r[1] - r[0] * r[24] for r in X]
beta = [Fraction(sum(r[a] * v for r, v in zip(X, y)), S) for a in range(k)]
b0 = Fraction(sum(y), n)
assert all(b0 + sum(beta[a] * r[a] for a in range(k)) == v for r, v in zip(X, y)), 'the fit is not exact'
assert b0 == 0 and all(b != 0 for b in beta)
# neither interaction is fitted exactly alone: both have the same difference between the two halves
G0 = [sum(a * b for a, b in zip(X[0], r)) for r in X]
e = [1 if (i == 0 or G0[i] != 0) else -1 for i in range(n)]
h12 = sum(e[i] * X[i][0] * X[i][1] for i in range(n)); h125 = sum(e[i] * X[i][0] * X[i][24] for i in range(n))
assert h12 == h125 != 0
print('52 runs: the first-order model fits x_1 x_2 - x_1 x_25 exactly; all %d coefficients are nonzero; '
      'difference between the halves of x_1 x_2 and of x_1 x_25: %d' % (k, h12))
