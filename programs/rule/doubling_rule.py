# The start of the doubling step for Theorem 3 (b), in the notation of Section 4.2 of the paper.
#   python3 doubling_rule.py       16 runs -> 32, 64, 128;   256 runs -> 512
# n0 = 2^m, m a power of 2, h = m/2, K = F_2[t]/(f), tau = t, c = tau/(tau+1)  (gamma in the paper).
#   X: u(g) = sum_e [ p_e chi(0, g tau^-e) - q_e chi(1, g c tau^e) ],   v(g) = sum_e [ q_e chi(0, g tau^-e / c) + p_e chi(1, g tau^e) ]
#   Y: the same with q replaced by its reversal, q~_e = q_(h-1-e)
#   S: chi(1, g c tau^(h-1)) for u(g),  chi(0, g / c) for v(g)
#   T: chi(1, g c) for u~(g),           chi(0, g tau^(1-h) / c) for v~(g)
# Checked: X, Y are orthogonal Latin hypercubes, the columns of S and of T are orthogonal, S splits X, T splits Y,
# X^T T = S^T Y, and the same after every step.  (In Lean: the step is lean/Theorem3/Doubling.lean; Theorem 3 (b) is
# proved in lean/Theorem3/Plus.lean, with the same step written for contrasts.)
# Also checked (Section 5): the runs of X split into n - k classes of consecutive runs, each a class of the design
# before the step in the upper or in the lower half; every column sums to zero on every class; two runs of the same
# class are at squared distance 2S and two runs of different classes at 2kS/n.  (lean/Theorem5/PowersOfTwo.lean.)
import os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rule import GF, pq
from doubling import hyp, step

def start(m):
    n = 1 << m; h = m // 2; K = GF(m - 1); tau = 2; top = 1 << (m - 1)
    c = K.mul(tau, K.inv(tau ^ 1)); ci = K.inv(c); ti = K.inv(tau)
    p, q = pq(m); qr = q[::-1]
    xs = np.arange(n)
    def chi(eps, y):
        f = (top if eps else 0) | y
        return np.array([1 - 2 * (bin(int(x) & f).count("1") & 1) for x in xs], dtype=np.int64)
    def u(g, q):
        return sum(p[e] * chi(0, K.mul(g, K.pow(ti, e))) - q[e] * chi(1, K.mul(g, K.mul(c, K.pow(tau, e)))) for e in range(h))
    def v(g, q):
        return sum(q[e] * chi(0, K.mul(g, K.mul(ci, K.pow(ti, e)))) + p[e] * chi(1, K.mul(g, K.pow(tau, e))) for e in range(h))
    G = range(1, 1 << (m - 1))
    X = np.array([u(g, q) for g in G] + [v(g, q) for g in G]).T
    Y = np.array([u(g, qr) for g in G] + [v(g, qr) for g in G]).T
    S = np.array([chi(1, K.mul(g, K.mul(c, K.pow(tau, h - 1)))) for g in G] + [chi(0, K.mul(g, ci)) for g in G]).T
    T = np.array([chi(1, K.mul(g, c)) for g in G] + [chi(0, K.mul(g, K.mul(ci, K.pow(ti, h - 1)))) for g in G]).T
    return X, Y, S, T

def distances(X, size):
    """classes = blocks of `size` consecutive runs; returns (columns sum to zero on classes, same-class = 2S, other = 2kS/n)"""
    n, k = X.shape; S = n * (n * n - 1) // 3
    cls = np.arange(n) // size
    zero = not X.reshape(n // size, size, k).sum(axis=1).any()
    G = X @ X.T; d = np.diag(G); E = d[:, None] + d[None, :] - 2 * G
    same = cls[:, None] == cls[None, :]; off = ~np.eye(n, dtype=bool)
    return zero, bool((E[same & off] == 2 * S).all()), bool((n * E[~same] == 2 * k * S).all())

if __name__ == "__main__":
    for m, steps in ((4, 3), (8, 1)):
        Q = start(m)
        print("start: the design of Theorem 3 (a),", Q[0].shape)
        for i in range(steps + 1):
            print("  ", Q[0].shape, hyp(*Q), " classes of", (1 << (m - 1)), "runs:", distances(Q[0], 1 << (m - 1)))
            if i < steps: Q = step(*Q)
