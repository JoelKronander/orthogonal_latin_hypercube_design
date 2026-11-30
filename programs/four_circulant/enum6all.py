# Exhaustive (or sampled) enumeration of six-row borders for n = 4q + 7, all types.
# Necessary conditions used as filters:
#  (N) N = q*rho + sum sigma_x^2                      (sum of the PAF equations)
#  (Q) rho*(h*rho - 2N) is a sum of two squares        (the complement of the column space of K in Q^6 is <1,1>,
#                                                       and the all-ones vector has squared length 6 - 4(N - q rho)/rho in it)
import sys, itertools, json, random, math
import numpy as np
from border6 import levels, EPS, find_K
def two_squares(m):
    if m < 0: return False
    if m == 0: return True
    p = 2
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0: m //= p; e += 1
            if p % 4 == 3 and e % 2: return False
        p += 1
    return not (m > 1 and m % 4 == 3)
def cols_of(sg, tv):
    cols = []
    for j in range(4):
        c = [-EPS[j][x] * v for x in range(4) for v in sg[x]]
        for tt in tv: c += [tt, -tt]
        cols.append(c)
    return cols
def run(n, limit=3, sample=None, seed=0, useQ=True):
    q = (n - 7) // 4; lev = levels(n); h = len(lev); N = 2 * sum(v * v for v in lev)
    rng = random.Random(seed); out = []; stats = {"multisets": 0, "passQ": 0, "passN": 0, "K": 0}
    def multisets():
        for t in range(0, 3):
            for tv in itertools.combinations(lev, t):
                rest = [v for v in lev if v not in tv]
                for sv in itertools.combinations(rest, 6 - 2 * t):
                    yield tv, sv
    ms = list(multisets()) if sample is None else None
    if ms is None:
        def gen():
            while True:
                t = rng.choice((0, 0, 0, 1, 1, 2)); vals = rng.sample(lev, 6 - t)
                yield tuple(vals[:t]), tuple(vals[t:])
        it = itertools.islice(gen(), sample)
    else:
        rng.shuffle(ms); it = ms
    for tv, sv in it:
        stats["multisets"] += 1
        rho = sum(v * v for v in sv) + 2 * sum(v * v for v in tv)
        R = N - q * rho
        if R < 0: continue
        if useQ and not two_squares(rho * (h * rho - 2 * N)): continue
        stats["passQ"] += 1
        ns = len(sv)
        # distribute singles over the four sequences: counts = q mod 2, <= q
        for assign in itertools.product(range(4), repeat=ns):
            cnt = [assign.count(x) for x in range(4)]
            if any((c - q) % 2 or c > q for c in cnt): continue
            for signs in itertools.product((1, -1), repeat=ns):
                if ns and signs[0] < 0: continue
                sig = [0, 0, 0, 0]
                for v, x, s in zip(sv, assign, signs): sig[x] += s * v
                if sum(z * z for z in sig) != R: continue
                stats["passN"] += 1
                sg = [[], [], [], []]
                for v, x, s in zip(sv, assign, signs): sg[x].append(s * v)
                K = find_K(cols_of(sg, tv), 6)
                if K is not None:
                    stats["K"] += 1
                    out.append({"n": n, "q": q, "f": 6, "singles": sg, "absent": list(tv), "rho": rho, "K": K.tolist()})
                    if len(out) >= limit: return out, stats
    return out, stats
if __name__ == "__main__":
    n = int(sys.argv[1]); limit = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    sample = int(sys.argv[3]) if len(sys.argv) > 3 else None
    out, stats = run(n, limit, sample)
    print(n, "q", (n - 7) // 4, stats, flush=True)
    for o in out: print(json.dumps(o))
    json.dump(out, open(f"b6_{n}.json", "w"))
