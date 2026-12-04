"""Checks the statement of Theorem 6 (`theorem6` in lean/Theorem6.lean) on the designs with n runs and n - 2
columns in ../../designs: every run has squared length (n - 2) A with A = (n^2 - 1)/3; the runs split
into two halves on which every column sums to zero; two runs of the same half have inner product -2A
and two runs of different halves are orthogonal.  The theorem assumes that A is squarefree; the design
with 28 runs (A = 261 = 9 * 29) is outside it and is checked all the same.
At the end the program checks the array with four rows and two columns of the remark "What the proofs use"
(Appendix B.5 of the paper): without the squarefree condition the conclusion can fail.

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

# The remark "What the proofs use" (Appendix B.5): the proof of Proposition 4 uses four properties, and
# Theorem 6 needs in addition that S/n is squarefree.  This array has the four properties, S/n = 9 is not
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
# it is the second case of Proposition 4: S/n = d h^2 with d = 1, h = 3, and z = (1, 3, 1, -5)
d, h, z = 1, 3, [1, 3, 1, -5]
G = [[sum(a * b for a, b in zip(X[i], X[j])) for j in range(n)] for i in range(n)]
assert sum(z) == 0 and sum(v * v for v in z) == n * h * h and all(sum(zi * r[l] for zi, r in zip(z, X)) == 0 for l in range(k))
assert all(G[i][j] == (S if i == j else 0) - S // n - d * z[i] * z[j] for i in range(n) for j in range(n))
dist = min(G[i][i] + G[j][j] - 2 * G[i][j] for i in range(n) for j in range(i))
assert dist == 2 * S - d * (2 * h + 2) ** 2 == 8 < 2 * k * S // n
print('the array with rows (5,1), (-3,3), (-1,-5), (-1,1): S = %d, S/n = %d, squared lengths of the rows %s, '
      'smallest squared distance %d against 2kS/n = %d' % (S, S // n, lengths, dist, 2 * k * S // n))
