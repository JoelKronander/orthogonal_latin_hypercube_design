# Border types for four circulant blocks of order q in the Goethals-Seidel array with a constant border.
# n = 4q + 4 (n even) or n = 4q + 5 (n odd, one extra row of zeros).
# Every absolute level lives in exactly one circulant (as a +/- pair or as a "single") or only in the border.
# usage: border.py n          -> prints all admissible (type, values, K)
import sys, itertools, json
import numpy as np

EPS = np.array([[1, -1, -1, -1], [1, 1, 1, -1], [1, -1, 1, 1], [1, 1, -1, 1]])  # sign of a,b,c,d in block column j

def levels(n):
    return list(range(1, n, 2)) if n % 2 == 0 else list(range(1, (n - 1) // 2 + 1))

def find_K(cols):
    """cols: four multisets (lists of 4 numbers); return 4x4 K with these columns (some order) pairwise orthogonal."""
    perms = [sorted(set(itertools.permutations(c))) for c in cols]
    c0 = perms[0][0]
    for c1 in perms[1]:
        if sum(x * y for x, y in zip(c0, c1)): continue
        for c2 in perms[2]:
            if sum(x * y for x, y in zip(c0, c2)) or sum(x * y for x, y in zip(c1, c2)): continue
            for c3 in perms[3]:
                if sum(x * y for x, y in zip(c0, c3)) or sum(x * y for x, y in zip(c1, c3)) or sum(x * y for x, y in zip(c2, c3)): continue
                return np.array([c0, c1, c2, c3]).T
    return None

def types(q):
    if q % 2 == 1:
        return [((1, 1, 1, 1), 0)]
    out = []
    for x in range(4):
        s = [0] * 4; s[x] = 4; out.append((tuple(s), 0))
        s = [0] * 4; s[x] = 2; out.append((tuple(s), 1))
    for x, y in itertools.combinations(range(4), 2):
        s = [0] * 4; s[x] = 2; s[y] = 2; out.append((tuple(s), 0))
    return out

def solutions(n, limit=None):
    q = (n - 4) // 4 if n % 2 == 0 else (n - 5) // 4
    lev = levels(n)
    N = 2 * sum(v * v for v in lev)
    res = []
    for (s, t) in types(q):
        ns = sum(s)
        for absvals in itertools.combinations(lev, ns):
            for tv in (itertools.combinations([v for v in lev if v not in absvals], t)):
                rho = sum(v * v for v in absvals) + 2 * sum(v * v for v in tv)
                # distribute the singles over the circulants, with signs
                for perm in set(itertools.permutations(absvals)):
                    groups, pos, ok = [], 0, True
                    for x in range(4):
                        g = perm[pos:pos + s[x]]; pos += s[x]
                        if list(g) != sorted(g): ok = False; break
                        groups.append(g)
                    if not ok: continue
                    for signs in itertools.product((1, -1), repeat=ns):
                        if signs[0] < 0: continue
                        sg, pos = [], 0
                        for x in range(4):
                            sg.append([signs[pos + i] * groups[x][i] for i in range(s[x])]); pos += s[x]
                        if N != q * rho + sum(sum(g) ** 2 for g in sg): continue
                        cols = []
                        for j in range(4):
                            c = [-EPS[j][x] * v for x in range(4) for v in sg[x]]
                            for tt in tv: c += [tt, -tt]
                            cols.append(c)
                        K = find_K(cols)
                        if K is not None:
                            res.append({"n": n, "q": q, "type": [list(s), t], "singles": [list(map(int, g)) for g in sg],
                                        "absent": list(tv), "rho": int(rho), "K": K.tolist()})
                            if limit and len(res) >= limit: return res
    return res

if __name__ == "__main__":
    n = int(sys.argv[1])
    r = solutions(n)
    print(n, "admissible borders:", len(r))
    seen = set()
    for x in r:
        key = (tuple(x["type"][0]), x["type"][1])
        if key in seen: continue
        seen.add(key); print(json.dumps(x))
