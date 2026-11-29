# Eleven-row borders for n = 4q + 11 (0 inside sequence a): a four-row quaternion block of four single entries
# stacked on a seven-row block that is orthogonal by itself (taken from the borders found for other run sizes,
# possibly scaled).   usage: comp11.py n
import sys, json, itertools, glob
import numpy as np
from border6 import levels, EPS, find_K
n = int(sys.argv[1]); q = (n - 11) // 4; assert 4 * q + 11 == n
lev = levels(n); h = len(lev); N = 2 * sum(v * v for v in lev)
blocks = []
for fn in sorted(glob.glob("b7_*.json")):
    for b in json.load(open(fn)):
        blocks.append(b)
out = []
for b in blocks:
    K7 = np.array(b["K"]); sg = b["singles"]; tv = b["absent"]
    base = max(abs(int(v)) for v in K7.flatten())
    g = int(np.gcd.reduce(np.abs(K7.flatten())))
    for num in range(1, h // max(1, base // g) + 1):
        # scale factor num/g (integer entries)
        Ks = K7 // g * num
        sgs = [[v // g * num for v in s] for s in sg]; tvs = [v // g * num for v in tv]
        used = {abs(v) for s in sgs for v in s} | set(tvs)
        if max(used) > h: continue
        # parity of the singles: sequence a holds 0, so it has q-1 non-zero entries
        cnt = [len(s) + 1 for s in sgs]
        if (cnt[0] - (q - 1)) % 2 or any((cnt[x] - q) % 2 for x in (1, 2, 3)): continue
        rho7 = int((Ks[:, 0] ** 2).sum()); sig7 = [sum(s) for s in sgs]
        free = [v for v in lev if v not in used]
        # meet in the middle over (xa, xb) and (xc, xd)
        def val(x, seq): return q * x * x + (sig7[seq] + x) ** 2
        tab = {}
        for xa in free:
            for sa in (1, -1):
                for xb in free:
                    if xb == xa: continue
                    for sb in (1, -1):
                        tab.setdefault(val(sa * xa, 0) + val(sb * xb, 1), []).append((sa * xa, sb * xb))
        target = N - q * rho7
        for xc in free:
            for sc in (1, -1):
                for xd in free:
                    if xd == xc: continue
                    for sd in (1, -1):
                        need = target - val(sc * xc, 2) - val(sd * xd, 3)
                        for (xa, xb) in tab.get(need, []):
                            if len({abs(xa), abs(xb), xc, xd}) < 4: continue
                            x = [xa, xb, sc * xc, sd * xd]
                            cols = [[-EPS[j][s] * x[s] for s in range(4)] for j in range(4)]
                            Q = find_K(cols, 4)
                            if Q is None: continue
                            K = np.vstack([Q, Ks]); G = K.T @ K
                            assert (G == G[0, 0] * np.eye(4, dtype=np.int64)).all()
                            out.append({"n": n, "q": q, "f": 11, "zero_in": 0,
                                        "singles": [sgs[s] + [x[s]] for s in range(4)], "absent": tvs,
                                        "rho": int(G[0, 0]), "K": K.tolist()})
                            if len(out) >= 6: break
                        if len(out) >= 6: break
                    if len(out) >= 6: break
                if len(out) >= 6: break
            if len(out) >= 6: break
        if len(out) >= 6: break
    if len(out) >= 6: break
print(n, "q", q, "eleven-row borders:", len(out))
for o in out[:3]: print(json.dumps(o))
if out: json.dump(out, open(f"b11_{n}.json", "w"))
