import numpy as np, json
X = np.load("rule256.npy").astype(np.int64); n, k = X.shape; S = n * (n * n - 1) // 3
out = {}
lev = list(range(-(n - 1), n, 2))
out["shape"] = [n, k]
out["every column is a permutation of the 256 levels"] = all(sorted(X[:, j].tolist()) == lev for j in range(k))
G = X.T @ X
out["largest |inner product| of two different columns"] = int(np.abs(G - np.diag(np.diag(G))).max())
out["squared length of every column equals n(n^2-1)/3"] = bool((np.diag(G) == S).all()); out["S"] = S
out["rank"] = int(np.linalg.matrix_rank(X.astype(float)))
out["columns all different, also up to sign"] = len({tuple(c) if c[0] > 0 else tuple(-c) for c in X.T}) == k
R = X @ X.T
off = R[~np.eye(n, dtype=bool)]
out["squared length of the runs (distinct values)"] = sorted(set(np.diag(R).tolist()))
out["inner products of two different runs (value: count)"] = {int(v): int(c) for v, c in zip(*np.unique(off, return_counts=True))}
D = np.diag(R)[:, None] + np.diag(R)[None, :] - 2 * R
dd = D[np.triu_indices(n, 1)]
out["squared distances between runs (value: count)"] = {int(v): int(c) for v, c in zip(*np.unique(dd, return_counts=True))}
# linear structure: binary digits of every column are affine functions of the digits of column 0
Dg = ((X + (n - 1)) // 2)
inv = np.zeros(n, dtype=int); inv[Dg[:, 0]] = np.arange(n); V = np.arange(n); aff = 0
for j in range(k):
    g = Dg[inv, j]; T = g[V[:, None] ^ V[None, :]] ^ g[:, None] ^ g[None, :] ^ g[0]; aff += int((T == 0).all())
out["columns whose binary digits are affine in the run label"] = aff
# second-order: largest |correlation| between a column and a product of two different columns, and with squares
Xf = X.astype(np.float64); best = 0.0; bsq = 0.0
cn = np.sqrt((Xf ** 2).sum(axis=0))
for a in range(k):
    P = Xf[:, a:a + 1] * Xf[:, a:]                    # products with columns b >= a
    Pc = P - P.mean(axis=0); pn = np.sqrt((Pc ** 2).sum(axis=0)); C = (Xf.T @ Pc) / (cn[:, None] * pn[None, :])
    bsq = max(bsq, float(np.abs(C[:, 0]).max()))
    if P.shape[1] > 1: best = max(best, float(np.abs(C[:, 1:]).max()))
out["largest |correlation| of a column with a product of two columns"] = round(best, 4)
out["largest |correlation| of a column with a squared column"] = round(bsq, 4)
# 2-d projections: largest |correlation| is 0; how evenly do pairs of columns fill a 16 x 16 grid?
cells = []
rng = np.random.default_rng(0)
for _ in range(2000):
    a, b = rng.choice(k, 2, replace=False)
    H = np.histogram2d(X[:, a], X[:, b], bins=16, range=[[-256, 256], [-256, 256]])[0]; cells.append(int((H == 0).sum()))
out["empty cells of a 16 x 16 grid in 2,000 random pairs of columns (min, median, max)"] = [int(np.min(cells)), float(np.median(cells)), int(np.max(cells))]
print(json.dumps(out, indent=1))
print("first 8 runs, first 10 columns:"); print(X[:8, :10])
