# The doubling step as a statement about matrices (not in the paper; lean/Theorem3/Doubling.lean until commit bb6919f).  X, Y: OLH(n, k);  S, T: n x k sign matrices.
#   python3 doubling.py     checks the hypotheses at every step, from 2 runs to 64 and from the rule to 64 and 512 runs
# Hypotheses: columns of S orthogonal, columns of T orthogonal; S splits X and T splits Y (in column j the runs with sign +1
# carry exactly one of l, -l for every level l > 0);  X^T T = S^T Y.
# Then X' = [[X + nS, Y - nT], [X - nS, -Y - nT]] is an OLH(2n, 2k), and (X', Y', S', T') satisfies the hypotheses again with
# Y' = [[Y - nT, X + nS], [Y + nT, -X + nS]],  S' = [[S, T], [S, -T]],  T' = [[T, S], [T, -S]].
import sys, numpy as np
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rule_plus as rp
def is_olh(X):
    n, k = X.shape; lev = np.arange(-(n - 1), n, 2); G = X.T @ X
    return all((np.sort(X[:, j]) == lev).all() for j in range(k)) and not (G - np.diag(np.diag(G))).any()
def orth(S): G = S.T @ S; return not (G - np.diag(np.diag(G))).any()
def splits(S, X):
    n, k = X.shape
    return all(sorted(abs(X[S[:, j] == 1, j]).tolist()) == list(range(1, n, 2)) for j in range(k))
def hyp(X, Y, S, T): return (is_olh(X), is_olh(Y), orth(S), orth(T), splits(S, X), splits(T, Y), bool((X.T @ T == S.T @ Y).all()))
def step(X, Y, S, T):
    n = X.shape[0]
    return (np.block([[X + n * S, Y - n * T], [X - n * S, -Y - n * T]]), np.block([[Y - n * T, X + n * S], [Y + n * T, -X + n * S]]),
            np.block([[S, T], [S, -T]]), np.block([[T, S], [T, -S]]))
if __name__ == "__main__":
    print('start with 2 runs, 1 column')
    Q = tuple(np.array([[1], [-1]]) for _ in range(4))
    for _ in range(6):
        print('  ', Q[0].shape, hyp(*Q)); Q = step(*Q)
    for k in (2, 3):
        m, P, D = rp.pair(k)
        X = rp.design(m, P); Y = rp.design(m, D)
        S = rp.design(m, [([(1, r)], r) for s, r in P]); T = rp.design(m, [([(1, r)], r) for s, r in D])
        print('start with the rule,', X.shape)
        Q = (X, Y, S, T)
        for _ in range(3 if k == 2 else 2):
            print('  ', Q[0].shape, hyp(*Q)); Q = step(*Q)
