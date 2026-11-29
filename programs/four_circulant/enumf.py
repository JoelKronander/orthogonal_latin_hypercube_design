# f-row borders (f odd) for four circulant blocks with the level 0 inside sequence a:  n = 4q + f.
# usage: enumf.py n f [limit] [maxK] [seed]
import sys, itertools, json, random
import numpy as np
from border6 import levels, find_K
from enum6all import cols_of
from enum7 import tables
def run(n, f, limit=3, maxK=10**9, seed=0, z=0):
    q = (n - f) // 4; assert 4 * q + f == n and n % 2 == 1
    lev = levels(n); N = 2 * sum(v * v for v in lev)
    rng = random.Random(seed); out = []; stats = {"multisets": 0, "valsN": 0, "passN": 0, "K": 0}
    T = {}
    ms = []
    for t in range(0, f // 2 + 1):
        for tv in itertools.combinations(lev, t):
            rest = [v for v in lev if v not in tv]
            for sv in itertools.combinations(rest, f - 2 * t):
                rho = sum(v * v for v in sv) + 2 * sum(v * v for v in tv)
                R = N - q * rho
                if R < 0 or 4 * R > f * rho: continue
                ms.append((tv, sv, rho, R))
    stats["multisets"] = len(ms); rng.shuffle(ms)
    for tv, sv, rho, R in ms:
        ns = len(sv)
        if ns not in T: T[ns] = tables(q, ns, z)
        A, meta = T[ns]
        if len(A) == 0: continue
        sig = A @ np.array(sv, dtype=np.int64)
        idx = np.nonzero((sig * sig).sum(axis=1) == R)[0]
        if len(idx) == 0: continue
        stats["valsN"] += 1
        for i in idx:
            stats["passN"] += 1
            if stats["passN"] > maxK: return out, stats
            assign, signs = meta[i]
            sg = [[], [], [], []]
            for v, x, s in zip(sv, assign, signs): sg[x].append(s * v)
            K = find_K(cols_of(sg, tv), f)
            if K is not None:
                stats["K"] += 1
                out.append({"n": n, "q": q, "f": f, "zero_in": z, "singles": sg, "absent": list(tv), "rho": rho, "K": K.tolist()})
                if len(out) >= limit: return out, stats
    return out, stats
if __name__ == "__main__":
    n = int(sys.argv[1]); f = int(sys.argv[2]); limit = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    maxK = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9; seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    out, stats = run(n, f, limit, maxK, seed)
    print(n, "f", f, "q", (n - f) // 4, stats, flush=True)
    for o in out: print(json.dumps(o))
    if out: json.dump(out, open(f"b{f}_{n}.json", "w"))
