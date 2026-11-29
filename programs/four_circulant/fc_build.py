# Build and check the design from four sequences found by fc.c.
# usage: fc_build.py result.json  [out.json]
import json, sys
import numpy as np

def circ(x):
    q = len(x)
    return np.array([[x[(j - i) % q] for j in range(q)] for i in range(q)], dtype=np.int64)

def build(n, seqs):
    a, b, c, d = seqs
    q = len(a)
    A, B, C, D = map(circ, (a, b, c, d))
    R = np.fliplr(np.eye(q, dtype=np.int64))
    G = np.block([[A, B @ R, C @ R, D @ R],
                  [-B @ R, A, D.T @ R, -C.T @ R],
                  [-C @ R, -D.T @ R, A, B.T @ R],
                  [-D @ R, C.T @ R, -B.T @ R, A]])
    al, be, ga, de = a[0], b[0], c[0], d[0]          # the singletons sit in position 0
    K = np.array([[-al, -be, -ga, -de],
                  [be, -al, -de, ga],
                  [ga, de, -al, -be],
                  [de, -ga, be, -al]], dtype=np.int64)
    border = np.kron(K, np.ones((1, q), dtype=np.int64))
    X = np.vstack([G, border])
    if n % 2 == 1:
        X = np.vstack([X, np.zeros((1, 4 * q), dtype=np.int64)])
    return X

def check(X, n):
    k = X.shape[1]
    lev = sorted(range(-(n - 1), n, 2)) if n % 2 == 0 else sorted(range(-(n - 1) // 2, (n - 1) // 2 + 1))
    latin = all(sorted(X[:, j].tolist()) == lev for j in range(k))
    Gm = X.T @ X
    orth = (Gm - np.diag(np.diag(Gm)) == 0).all()
    return X.shape[0] == n, latin, bool(orth)

if __name__ == "__main__":
    r = json.load(open(sys.argv[1]))
    X = build(r["n"], r["seqs"])
    print(r["n"], X.shape, check(X, r["n"]))
    if len(sys.argv) > 2:
        json.dump({"n": r["n"], "k": X.shape[1], "seqs": r["seqs"], "rows": X.tolist()}, open(sys.argv[2], "w"))
