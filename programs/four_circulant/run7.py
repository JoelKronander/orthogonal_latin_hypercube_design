# Four circulant blocks with a seven-row border and the level 0 inside sequence a:  n = 4q + 7, 4q columns.
#   run7.py n [nseeds] [L] [m1] [trials]   -> d7_<n>.json  (uses b7_<n>.json from enum7.py, mitm compiled from mitm.c, small.py)
import sys, json, random, subprocess, os
import numpy as np
from border6 import levels
HERE = os.path.dirname(os.path.abspath(__file__))
def spec(n, b, seed, fspec):
    rng = random.Random(seed); q = b["q"]; z = b["zero_in"]
    used = {abs(v) for g in b["singles"] for v in g} | set(b["absent"])
    rest = [v for v in levels(n) if v not in used]; rng.shuffle(rest)
    seqs, pos = [], 0
    for x in range(4):
        vals = list(b["singles"][x]) + ([0] if x == z else [])
        npairs = (q - len(vals)) // 2
        for v in rest[pos:pos + npairs]: vals += [v, -v]
        pos += npairs; seqs.append(vals)
    assert pos == len(rest) and all(len(s) == q for s in seqs), (pos, len(rest), [len(s) for s in seqs])
    with open(fspec, "w") as f:
        f.write(f"{q} {b['rho']}\n")
        for s in seqs: f.write(" ".join(map(str, s)) + "\n")
def circ(x):
    q = len(x); return np.array([[x[(j - i) % q] for j in range(q)] for i in range(q)], dtype=np.int64)
def build(K, seqs):
    a, b, c, d = seqs; q = len(a)
    A, B, C, D = map(circ, (a, b, c, d)); R = np.fliplr(np.eye(q, dtype=np.int64))
    G = np.block([[A, B @ R, C @ R, D @ R], [-B @ R, A, D.T @ R, -C.T @ R],
                  [-C @ R, -D.T @ R, A, B.T @ R], [-D @ R, C.T @ R, -B.T @ R, A]])
    return np.vstack([G, np.kron(np.array(K, dtype=np.int64), np.ones((1, q), dtype=np.int64))])
def check(X, n):
    lev = list(range(-(n - 1) // 2, (n - 1) // 2 + 1))
    Gm = X.T @ X
    return X.shape[0] == n and all(sorted(X[:, j].tolist()) == lev for j in range(X.shape[1])) and bool((Gm - np.diag(np.diag(Gm)) == 0).all())
if __name__ == "__main__":
    n = int(sys.argv[1]); nseeds = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    L = sys.argv[3] if len(sys.argv) > 3 else "200000"; m1 = sys.argv[4] if len(sys.argv) > 4 else "1"
    trials = sys.argv[5] if len(sys.argv) > 5 else "5"
    borders = json.load(open(f"b7_{n}.json")); q = borders[0]["q"]
    for seed in range(nseeds):
        b = borders[seed % len(borders)]
        fs = f"/tmp/s7_{n}_{seed}.spec"; fr = f"/tmp/r7_{n}_{seed}.json"; spec(n, b, seed, fs)
        if q <= 5:
            rc = subprocess.run(["python3", os.path.join(HERE, "small.py"), fs, fr], capture_output=True).returncode
        else:
            p = subprocess.run([os.path.join(HERE, "mitm"), fs, L, m1, str(seed + 1), trials], capture_output=True, text=True)
            rc = p.returncode
            if rc == 0: open(fr, "w").write(p.stdout)
        if rc != 0: continue
        r = json.load(open(fr)); X = build(b["K"], r["seqs"]); ok = check(X, n)
        print(n, "seed", seed, X.shape, "OLH" if ok else "FAILED", flush=True)
        if ok:
            json.dump({"n": n, "k": int(X.shape[1]), "border": b, "seqs": r["seqs"], "rows": X.tolist()}, open(f"d7_{n}.json", "w"))
            print("seqs", r["seqs"]); print("border", b); sys.exit(0)
    print(n, "no design in", nseeds, "seeds"); sys.exit(2)
