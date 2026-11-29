# Eight-row constant borders for four circulant blocks of order q:  n = 4q + 8 (n even) or n = 4q + 9 (n odd).
# Type A (q odd):  one circulant carries three singles s1,s2,s3 with s2*s3 = t^2 (t a level that occurs only
#                  in the border), the other three carry one single each.
#                  K = [quaternion block of the first singles ; block built from (-s2,-s3,t,-t)].
# Type B (q even): every circulant carries two singles; K = two quaternion blocks.
# usage: border8.py n [seed] [out.spec out.border.json]
import sys, itertools, json, random, math
import numpy as np
from border import levels, EPS, find_K

def sum_sq(n): return 2 * sum(v * v for v in levels(n))

def typeA(n, q):
    lev = levels(n); N = sum_sq(n); S = set(lev); out = []
    geo = [(s2, s3, math.isqrt(s2 * s3)) for s2 in lev for s3 in lev if s2 < s3 and math.isqrt(s2 * s3) ** 2 == s2 * s3 and math.isqrt(s2 * s3) in S]
    for (s2, s3, t) in geo:
        rest = [v for v in lev if v not in (s2, s3, t)]
        for s1 in rest:
            for sg in (1, -1):
                for trip in itertools.combinations([v for v in rest if v != s1], 3):
                    Ssum = sum(v * v for v in trip)
                    rho = s1 * s1 + Ssum + (s2 + s3) ** 2
                    if N == q * rho + (sg * s1 + s2 + s3) ** 2 + Ssum:
                        out.append((sg * s1, s2, s3, t, trip, rho))
    return out

def borderA(n, q, sol, x, rng):
    s1, s2, s3, t, trip, rho = sol
    others = list(trip); rng.shuffle(others)
    singles = [[] for _ in range(4)]; first = [0] * 4; it = iter(others)
    for y in range(4):
        if y == x: singles[y] = [s1, s2, s3]; first[y] = s1
        else: v = next(it); singles[y] = [v]; first[y] = v
    Q = find_K([[-EPS[j][y] * first[y] for y in range(4)] for j in range(4)])
    p, r = -s2, -s3
    tmpl = np.array([[p, r, t, -t], [t, -t, r, p], [-t, t, p, r], [r, p, -t, t]]).T      # columns c1..c4
    Kp = tmpl * EPS[:, x][None, :]
    K = np.vstack([Q, Kp])
    return {"n": n, "q": q, "singles": [[int(v) for v in g] for g in singles], "absent": [int(t)], "rho": int(rho), "K": K.tolist()}

def typeB(n, q, rng, tries=200000):
    lev = levels(n); N = sum_sq(n)
    for _ in range(tries):
        vals = rng.sample(lev, 8); sg = [rng.choice((1, -1)) for _ in range(8)]
        s = [[sg[2 * x] * vals[2 * x], sg[2 * x + 1] * vals[2 * x + 1]] for x in range(4)]
        rho = sum(v * v for v in vals)
        if N == q * rho + sum((g[0] + g[1]) ** 2 for g in s):
            Q1 = find_K([[-EPS[j][y] * s[y][0] for y in range(4)] for j in range(4)])
            Q2 = find_K([[-EPS[j][y] * s[y][1] for y in range(4)] for j in range(4)])
            return {"n": n, "q": q, "singles": s, "absent": [], "rho": int(rho), "K": np.vstack([Q1, Q2]).tolist()}
    return None

def make(n, seed):
    rng = random.Random(seed)
    q = (n - 8) // 4 if n % 2 == 0 else (n - 9) // 4
    if q % 2 == 1:
        sols = typeA(n, q)
        if not sols: return None, 0
        return borderA(n, q, rng.choice(sols), rng.randrange(4), rng), len(sols)
    b = typeB(n, q, rng)
    return b, (1 if b else 0)

def write_spec(n, b, seed, fspec, fborder):
    rng = random.Random(seed * 7919 + 1); q = b["q"]
    used = {abs(v) for g in b["singles"] for v in g} | set(b["absent"])
    rest = [v for v in levels(n) if v not in used]; rng.shuffle(rest)
    seqs, pos = [], 0
    for x in range(4):
        npairs = (q - len(b["singles"][x])) // 2; vals = list(b["singles"][x])
        for v in rest[pos:pos + npairs]: vals += [v, -v]
        pos += npairs; seqs.append(vals)
    assert pos == len(rest) and all(len(s) == q for s in seqs), (pos, len(rest), [len(s) for s in seqs])
    with open(fspec, "w") as f:
        f.write(f"{q} {b['rho']}\n")
        for s in seqs: f.write(" ".join(map(str, s)) + "\n")
    json.dump(b, open(fborder, "w"))

if __name__ == "__main__":
    n = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    b, cnt = make(n, seed)
    if b is None: print(n, "no eight-row border of type A/B"); sys.exit(1)
    K = np.array(b["K"]); G = K.T @ K
    assert (G == b["rho"] * np.eye(4, dtype=int)).all(), G
    print(n, "q =", b["q"], "columns =", 4 * b["q"], "border solutions:", cnt, "singles", b["singles"], "absent", b["absent"], "rho", b["rho"])
    if len(sys.argv) > 4: write_spec(n, b, seed, sys.argv[3], sys.argv[4])
