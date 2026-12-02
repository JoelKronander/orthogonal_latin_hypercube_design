"""Checks the statement of Theorem 6 (`theorem6` in lean/Theorem6.lean) on the designs with n runs and n - 2
columns in ../../designs: every run has squared length (n - 2) A with A = (n^2 - 1)/3; the runs split
into two halves on which every column sums to zero; two runs of the same half have inner product -2A
and two runs of different halves are orthogonal.  The theorem assumes that A is squarefree; the design
with 28 runs (A = 261 = 9 * 29) is outside it and is checked all the same.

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
