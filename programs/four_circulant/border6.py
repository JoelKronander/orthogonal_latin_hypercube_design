# Six-row borders for four circulant blocks of order q (Goethals-Seidel array): n = 4q + 7 (odd n, one row of zeros)
# or n = 4q + 6 is not admissible.  Generalises border.py (four rows) to f rows.
# Every absolute level lies in exactly one circulant (as a +/- pair or as a single entry whose negative is in the border)
# or only in the border (as a pair).   usage: border6.py n [f] [limit]
import sys, itertools, json, random
import numpy as np
EPS = np.array([[1, -1, -1, -1], [1, 1, 1, -1], [1, -1, 1, 1], [1, 1, -1, 1]])  # sign of a,b,c,d in block column j

def levels(n):
    return list(range(1, n, 2)) if n % 2 == 0 else list(range(1, (n - 1) // 2 + 1))

def find_K(cols, f):
    """cols: four lists of f numbers; return f x 4 matrix with these columns (entries reordered) pairwise orthogonal."""
    perms = np.array(list(itertools.permutations(range(f))))
    c = [np.array(x, dtype=np.int64) for x in cols]
    c0 = c[0]
    P1 = c[1][perms]; P1 = np.unique(P1[P1 @ c0 == 0], axis=0)
    if len(P1) == 0: return None
    P2 = c[2][perms]; P2 = np.unique(P2[P2 @ c0 == 0], axis=0)
    if len(P2) == 0: return None
    P3 = c[3][perms]; P3 = np.unique(P3[P3 @ c0 == 0], axis=0)
    if len(P3) == 0: return None
    G12 = P1 @ P2.T; G13 = P1 @ P3.T; G23 = P2 @ P3.T
    for i in range(len(P1)):
        j2 = np.nonzero(G12[i] == 0)[0]
        if len(j2) == 0: continue
        j3 = np.nonzero(G13[i] == 0)[0]
        if len(j3) == 0: continue
        sub = G23[np.ix_(j2, j3)] == 0
        if sub.any():
            a, b = np.argwhere(sub)[0]
            return np.array([c0, P1[i], P2[j2[a]], P3[j3[b]]]).T
    return None

def types(q, f):
    out = []
    for s in itertools.product(range(f + 1), repeat=4):
        if any((x - q) % 2 for x in s): continue
        if any(x > q for x in s): continue
        r = f - sum(s)
        if r < 0 or r % 2: continue
        out.append((s, r // 2))
    return out

def solutions(n, f, limit=None, seed=0, maxtries=200000):
    q = (n - f - (n % 2)) // 4
    assert 4 * q + f + (n % 2) == n
    lev = levels(n); N = 2 * sum(v * v for v in lev)
    rng = random.Random(seed)
    res = []; tries = 0
    tps = types(q, f)
    while tries < maxtries:
        tries += 1
        s, t = rng.choice(tps)
        ns = sum(s)
        vals = rng.sample(lev, ns)
        sg, pos = [], 0
        for x in range(4):
            sg.append([rng.choice((1, -1)) * v for v in vals[pos:pos + s[x]]]); pos += s[x]
        sig = sum(sum(g) ** 2 for g in sg)
        rem = N - sig
        if rem % q: continue
        rho = rem // q
        need = rho - sum(v * v for v in vals)       # = 2 * sum of squares of the t border-only levels
        if need < 0 or need % 2: continue
        need //= 2
        rest = [v for v in lev if v not in vals]
        tvs = [tv for tv in itertools.combinations(rest, t) if sum(v * v for v in tv) == need]
        if not tvs: continue
        tv = rng.choice(tvs)
        cols = []
        for j in range(4):
            c = [-EPS[j][x] * v for x in range(4) for v in sg[x]]
            for tt in tv: c += [tt, -tt]
            cols.append(c)
        K = find_K(cols, f)
        if K is not None:
            res.append({"n": n, "q": q, "f": f, "type": [list(s), t], "singles": [list(map(int, g)) for g in sg],
                        "absent": list(map(int, tv)), "rho": int(rho), "K": K.tolist()})
            if limit and len(res) >= limit: break
    return res, tries

if __name__ == "__main__":
    n = int(sys.argv[1]); f = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    r, tries = solutions(n, f, limit)
    print(n, "f =", f, "borders found:", len(r), "in", tries, "tries")
    seen = set()
    for x in r:
        key = (tuple(x["type"][0]), x["type"][1])
        if key in seen: continue
        seen.add(key); print(json.dumps(x))
