"""The complement of a design.  For a design X with n runs and k columns (integer scaling, S the squared
length of a column), M = S I - (S/n) J - X X^T is S times the orthogonal projection onto the vectors that
are orthogonal to all columns and to the all-ones vector; its rank is n - 1 - k.  Row i of M is the
"shadow" of run i, and |x_i - x_j|^2 = 2S - (M_ii + M_jj - 2 M_ij): two runs are far apart exactly when
their shadows are close, and two runs with the same shadow are at squared distance exactly 2S.

    python3 shadows.py

1. For every design in ../../designs with at most 130 runs: the rank of M, the number of distinct
   shadows, the sizes of the largest sets of runs with the same shadow, and the smallest squared distance
   between two runs divided by the bound 2kS/n of Theorem 5.
2. For the 40 designs from circulant blocks with a border (Propositions 1 and 2): M is constant on every
   circulant block, so all runs of a block have the same shadow and are pairwise at squared distance 2S.
   (Reason: the cyclic shift of the blocks maps the design to itself, and there are as many blocks of
   columns as blocks of runs, so the columns span every vector that sums to zero on each block and
   vanishes on the border; the complement is orthogonal to these.)
"""
import glob, json, os, re
from collections import Counter
import numpy as np

DES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs')

def scale(X):
    n = X.shape[0]; lev = sorted(X[:, 0].tolist())
    if lev == list(range(-(n - 1), n, 2)): return X
    if lev == list(range(-(n - 1) // 2, (n - 1) // 2 + 1)): return 2 * X      # centred levels, odd n
    raise ValueError('levels %s' % lev[:4])

def complement(X):
    """3n M, an integer matrix"""
    n = X.shape[0]; S3 = n * (n * n - 1)
    return S3 * n * np.eye(n, dtype=np.int64) - S3 - 3 * n * (X @ X.T)

designs = []
for p in sorted(glob.glob(os.path.join(DES, 'olh*_*.txt'))):
    X = np.array([[int(t) for t in re.split(r'[ ,\t]+', l.strip())] for l in open(p) if l.strip() and not l.startswith('#')], dtype=np.int64)
    designs.append((os.path.basename(p)[:-4], X, None))
for key, v in json.load(open(os.path.join(DES, 'all_designs.json'))).items():
    X = np.array(v['X'], dtype=np.int64)
    blocks = (X.shape[1] // 2, 2) if v['kind'].startswith('two circulant') else None
    designs.append((v['kind'] + ' ' + key, X, blocks))
for v in json.load(open(os.path.join(DES, 'designs_fc.json'))):
    X = np.array(v['rows'], dtype=np.int64)
    designs.append(('four circulant blocks %d,%d' % (v['n'], v['k']), X, (v['block_order'], (v['n'] - v['border_rows']) // v['block_order'])))

print('%4s %4s %5s %8s  %-26s %-9s %s' % ('n', 'k', 'rank', 'shadows', 'largest sets', 'dist/bnd', 'design'))
rows = []; nblock = okblock = 0
for name, X, blocks in designs:
    X = scale(X); n, k = X.shape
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
