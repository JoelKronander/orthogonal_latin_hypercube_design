# Seven-row borders for four circulant blocks of order q with the level 0 inside one of the sequences:
#   n = 4q + 7 (odd), no row of zeros.  The sequence z that holds 0 has q - 1 non-zero entries.
# usage: enum7.py n [limit] [maxK] [seed]
import sys, itertools, json, random
import numpy as np
from border6 import levels, EPS, find_K
from enum6all import cols_of
def tables(q, ns, z):
    A = []; meta = []
    for assign in itertools.product(range(4), repeat=ns):
        cnt = [assign.count(x) for x in range(4)]
        ok = True
        for x in range(4):
            par = (q - 1) if x == z else q
            if (cnt[x] - par) % 2 or cnt[x] > par: ok = False
        if not ok: continue
        for signs in itertools.product((1, -1), repeat=ns):
            if signs[0] < 0: continue
            M = np.zeros((4, ns), dtype=np.int64)
            for i, (x, s) in enumerate(zip(assign, signs)): M[x, i] = s
            A.append(M); meta.append((assign, signs))
    return (np.array(A) if A else np.zeros((0, 4, ns), dtype=np.int64)), meta
def run(n, limit=3, maxK=10**9, seed=0, z=0, f=7):
    q = (n - f) // 4; assert 4 * q + f == n
    lev = levels(n); h = len(lev); N = 2 * sum(v * v for v in lev)
    rng = random.Random(seed); out = []; stats = {"multisets": 0, "valsN": 0, "passN": 0, "K": 0}
    T = {ns: tables(q, ns, z) for ns in range(f, 0, -2) if ns <= 5}
    ms = []
    for t in range(1, f // 2 + 1):
        if f - 2 * t > 5: continue
        for tv in itertools.combinations(lev, t):
            rest = [v for v in lev if v not in tv]
            for sv in itertools.combinations(rest, f - 2 * t):
                rho = sum(v * v for v in sv) + 2 * sum(v * v for v in tv)
                R = N - q * rho
                if R < 0 or 4 * R > f * rho: continue
                ms.append((tv, sv, rho, R))
    stats["multisets"] = len(ms); rng.shuffle(ms)
    for tv, sv, rho, R in ms:
        A, meta = T[len(sv)]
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
    n = int(sys.argv[1]); limit = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    maxK = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    out, stats = run(n, limit, maxK, seed)
    print(n, "q", (n - 7) // 4, stats, flush=True)
    for o in out: print(json.dumps(o))
    json.dump(out, open(f"b7_{n}.json", "w"))
