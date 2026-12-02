"""The complement of a design.  For a design X with n runs and k columns (integer scaling, S the squared
length of a column), M = S I - (S/n) J - X X^T is S times the orthogonal projection onto the vectors that
are orthogonal to all columns and to the all-ones vector; its rank is n - 1 - k.  Row i of M is the
"shadow" of run i, and |x_i - x_j|^2 = 2S - (M_ii + M_jj - 2 M_ij): two runs are far apart exactly when
their shadows are close, and two runs with the same shadow are at squared distance exactly 2S.

    python3 shadows.py

1. For every design in ../../designs with at most 130 runs: the rank of M, the number of distinct
   shadows, the sizes of the largest sets of runs with the same shadow, and the smallest squared distance
   between two runs divided by the bound 2kS/n of Theorem 5.
2. For the designs from circulant blocks with a border (Proposition 1, or four blocks): M is constant on every
   circulant block, so all runs of a block have the same shadow and are pairwise at squared distance 2S.
   (Reason: the cyclic shift of the blocks maps the design to itself, and there are as many blocks of
   columns as blocks of runs, so the columns span every vector that sums to zero on each block and
   vanishes on the border; the complement is orthogonal to these.)
"""
import os, sys
from collections import Counter
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs'))
from designs import text_files, four_circulant_file, integer_scaling

def complement(X):
    """3n M, an integer matrix"""
    n = X.shape[0]; S3 = n * (n * n - 1)
    return S3 * n * np.eye(n, dtype=np.int64) - S3 - 3 * n * (X @ X.T)

def two_circulant_order(rows):
    """q if the design has the form of Proposition 1 (two circulant blocks of order q and a border), else None"""
    k = len(rows[0]); q = k // 2
    if k % 2 or len(rows) < 2 * q: return None
    a, b = rows[0][:q], rows[0][q:]
    top = all(rows[i] == [a[(j - i) % q] for j in range(q)] + [b[(j - i) % q] for j in range(q)] for i in range(q))
    mid = all(rows[q + i] == [-b[(i - j) % q] for j in range(q)] + [a[(i - j) % q] for j in range(q)] for i in range(q))
    brd = all(len(set(r[:q])) == 1 and len(set(r[q:])) == 1 for r in rows[2 * q:])
    return q if top and mid and brd else None

designs = []
for name, rows in text_files():
    q = two_circulant_order(rows)
    designs.append((name, np.array(integer_scaling(rows), dtype=np.int64), (q, 2) if q else None))
for v in four_circulant_file():
    X = np.array(integer_scaling(v['rows']), dtype=np.int64)
    designs.append(('four circulant blocks %d,%d' % (v['n'], v['k']), X, (v['block_order'], 4)))

print('%4s %4s %5s %8s  %-26s %-9s %s' % ('n', 'k', 'rank', 'shadows', 'largest sets', 'dist/bnd', 'design'))
rows = []; nblock = okblock = 0
for name, X, blocks in designs:
    n, k = X.shape
    if n > 130: continue
    S = n * (n * n - 1) // 3
    assert (X.T @ X == S * np.eye(k, dtype=np.int64)).all(), name
    M = complement(X); G = X @ X.T
    rank = np.linalg.matrix_rank(M.astype(float) / (3.0 * n * S), tol=1e-9)
    assert rank == n - 1 - k
    sets = sorted(Counter(tuple(r) for r in M.tolist()).values(), reverse=True)
    D2 = (np.diag(G)[:, None] + np.diag(G)[None, :] - 2 * G).astype(float); np.fill_diagonal(D2, np.inf)
    rows.append((n, k, rank, len(sets), str(sets[:6]), D2.min() * n / (2 * k * S), name))
    if blocks:
        q, nb = blocks; nblock += 1
        const = all((M[b * q:(b + 1) * q] == M[b * q]).all() for b in range(nb))
        simplex = all(G[i, i] + G[j, j] - 2 * G[i, j] == 2 * S for b in range(nb)
                      for i in range(b * q, (b + 1) * q) for j in range(b * q, (b + 1) * q) if i != j)
        assert const and simplex, name
        okblock += 1
for r in sorted(rows): print('%4d %4d %5d %8d  %-26s %-9.4f %s' % r)
print('designs from circulant blocks: %d; complement constant on every block and blocks are simplices: %d' % (nblock, okblock))
