# Four circulant blocks with a constant four-row border: specification, construction and check.
#   fc2.py spec n seed out.spec out.border.json     -> choose a border and a random split of the +/- pairs
#   fc2.py build n border.json result.json out.json  -> build the n x (n-4) or n x (n-5) design and check it
import sys, json, random, itertools
import numpy as np
from border import levels, EPS, find_K

def quaternion_border(n, rng):
    q = (n - 4) // 4 if n % 2 == 0 else (n - 5) // 4
    lev = levels(n); N = 2 * sum(v * v for v in lev)
    if N % (q + 1): return None
    rho = N // (q + 1)
    quads = [c for c in itertools.combinations(lev, 4) if sum(v * v for v in c) == rho]
    if not quads: return None
    s = list(rng.choice(quads)); rng.shuffle(s)
    cols = [[-EPS[j][x] * s[x] for x in range(4)] for j in range(4)]
    K = find_K(cols)
    return {"n": n, "q": q, "singles": [[int(v)] for v in s], "absent": [], "rho": int(rho), "K": K.tolist()}

def spec(n, seed, fspec, fborder):
    rng = random.Random(seed)
    q = (n - 4) // 4 if n % 2 == 0 else (n - 5) // 4
    if q % 2 == 1:
        b = quaternion_border(n, rng)
    else:
        from border import solutions
        sols = solutions(n)
        b = rng.choice(sols) if sols else None
    if b is None:
        print("no constant border for", n); sys.exit(1)
    used = {abs(v) for g in b["singles"] for v in g} | set(b["absent"])
    rest = [v for v in levels(n) if v not in used]; rng.shuffle(rest)
    seqs, pos = [], 0
    for x in range(4):
        npairs = (q - len(b["singles"][x])) // 2
        vals = list(b["singles"][x])
        for v in rest[pos:pos + npairs]: vals += [v, -v]
        pos += npairs; seqs.append(vals)
    assert pos == len(rest) and all(len(s) == q for s in seqs)
    with open(fspec, "w") as f:
        f.write(f"{q} {b['rho']}\n")
        for s in seqs: f.write(" ".join(map(str, s)) + "\n")
    json.dump(b, open(fborder, "w"))
    print("spec written:", n, "q =", q, "rho =", b["rho"], "singles", b["singles"])

def circ(x):
    q = len(x)
    return np.array([[x[(j - i) % q] for j in range(q)] for i in range(q)], dtype=np.int64)

def build(n, K, seqs):
    a, b, c, d = seqs; q = len(a)
    A, B, C, D = map(circ, (a, b, c, d)); R = np.fliplr(np.eye(q, dtype=np.int64))
    G = np.block([[A, B @ R, C @ R, D @ R], [-B @ R, A, D.T @ R, -C.T @ R],
                  [-C @ R, -D.T @ R, A, B.T @ R], [-D @ R, C.T @ R, -B.T @ R, A]])
    X = np.vstack([G, np.kron(np.array(K, dtype=np.int64), np.ones((1, q), dtype=np.int64))])
    if n % 2 == 1: X = np.vstack([X, np.zeros((1, 4 * q), dtype=np.int64)])
    return X

def check(X, n):
    lev = sorted(range(-(n - 1), n, 2)) if n % 2 == 0 else sorted(range(-(n - 1) // 2, (n - 1) // 2 + 1))
    latin = all(sorted(X[:, j].tolist()) == lev for j in range(X.shape[1]))
    Gm = X.T @ X
    return X.shape[0] == n and latin and bool((Gm - np.diag(np.diag(Gm)) == 0).all())

if __name__ == "__main__":
    if sys.argv[1] == "spec":
        spec(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5])
    else:
        n = int(sys.argv[2]); b = json.load(open(sys.argv[3])); r = json.load(open(sys.argv[4]))
        X = build(n, b["K"], r["seqs"]); ok = check(X, n)
        print(n, X.shape, "OLH" if ok else "FAILED")
        if ok: json.dump({"n": n, "k": X.shape[1], "border": b, "seqs": r["seqs"], "rows": X.tolist()}, open(sys.argv[5], "w"))
