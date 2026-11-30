"""The coefficient matrix of the rule is the array of Proposition 1 without a border (proof of Theorem 3 (a)).

    python3 blocks.py 4
    python3 blocks.py 8

n = 2^m.  The non-zero elements of K are ordered as the powers of a generator w, and M_c is the matrix of
y -> c y on them, a circulant permutation matrix.  With T = M_tau the script checks, in exact integers,

    * the coefficient matrix of the columns u(g), v(g) on the contrasts (0, y), (1, y) is
          [  A    B  ]
          [ -B^T  A^T ]     with  A = p(T^-1),  B = M_gamma^-1 q(T^-1);
    * A and B are circulant;
    * A A^T + B B^T = ((4^m - 1)/3) I, so the columns of the coefficient matrix are orthogonal.
"""
import sys
import numpy as np
from rule import GF, pq


def main(m):
    K = GF(m - 1); N = (1 << (m - 1)) - 1; tau = 2; h = m // 2
    p, q = pq(m)
    gam = K.mul(tau, K.inv(tau ^ 1))
    # a generator of K*
    w = next(a for a in range(2, N + 2) if all(K.pow(a, N // r) != 1 for r in range(2, N + 1) if N % r == 0))
    elems = [K.pow(w, i) for i in range(N)]; pos = {a: i for i, a in enumerate(elems)}
    assert len(pos) == N

    def M(c):                      # matrix of y -> c y: entry (y, g) is 1 when y = c g
        P = np.zeros((N, N), dtype=object)
        for g in elems: P[pos[K.mul(c, g)], pos[g]] = 1
        return P

    def poly(coef, P):             # coef[0] I + coef[1] P + ...
        R = np.zeros((N, N), dtype=object); Q = np.eye(N, dtype=object)
        for c in coef: R = R + c * Q; Q = Q.dot(P)
        return R

    T = M(tau); Ti = M(K.inv(tau))
    A = poly(p, Ti); B = M(K.inv(gam)).dot(poly(q, Ti))

    # the coefficient matrix, straight from the definition of u(g) and v(g)
    R = np.zeros((2 * N, 2 * N), dtype=object)
    ti = K.inv(tau); gi = K.inv(gam)
    for g in elems:
        j = pos[g]
        for e in range(h):
            R[pos[K.mul(g, K.pow(ti, e))], j] += p[e]                              # u(g): p_e chi(0, g tau^-e)
            R[N + pos[K.mul(g, K.mul(gam, K.pow(tau, e)))], j] += -q[e]            # u(g): -q_e chi(1, g gamma tau^e)
            R[pos[K.mul(K.mul(g, K.pow(ti, e)), gi)], N + j] += q[e]               # v(g): q_e chi(0, g tau^-e / gamma)
            R[N + pos[K.mul(g, K.pow(tau, e))], N + j] += p[e]                     # v(g): p_e chi(1, g tau^e)
    block = np.block([[A, B], [-B.T, A.T]])
    circ = lambda C: all(C[(i + 1) % N, (j + 1) % N] == C[i, j] for i in range(N) for j in range(N))
    c0 = (4 ** m - 1) // 3
    G = A.dot(A.T) + B.dot(B.T)
    print(f"m = {m}: n = {1 << m}, blocks of order {N}, generator {w}")
    print("  coefficient matrix has the blocks A, B, -B^T, A^T:", bool((R == block).all()))
    print("  A and B are circulant:", circ(A), circ(B))
    print("  A A^T + B B^T = ((4^m - 1)/3) I:", bool((G == c0 * np.eye(N, dtype=object)).all()))
    print("  columns of the coefficient matrix orthogonal:", bool((R.T.dot(R) == c0 * np.eye(2 * N, dtype=object)).all()))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
