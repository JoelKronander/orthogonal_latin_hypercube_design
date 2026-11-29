# Exhaustive search over the orders of four short sequences (q <= 5).  usage: small.py spec out.json
import sys, json, itertools
L = open(sys.argv[1]).read().split("\n"); q, rho = map(int, L[0].split())
seqs = [list(map(int, l.split())) for l in L[1:5]]; d = q // 2
def paf(x): return tuple(sum(x[i] * x[(i + s) % q] for i in range(q)) for s in range(1, d + 1))
tabs = []
for s in seqs:
    t = {}
    for p in itertools.permutations(s[1:]):
        x = [s[0]] + list(p); t.setdefault(paf(x), x)
    tabs.append(t)
ab = {}
for pa, xa in tabs[0].items():
    for pb, xb in tabs[1].items(): ab.setdefault(tuple(u + v for u, v in zip(pa, pb)), (xa, xb))
for pc, xc in tabs[2].items():
    for pd, xd in tabs[3].items():
        need = tuple(-rho - u - v for u, v in zip(pc, pd))
        if need in ab:
            xa, xb = ab[need]; json.dump({"q": q, "rho": rho, "seqs": [xa, xb, xc, xd]}, open(sys.argv[2], "w")); print("found"); sys.exit(0)
print("none"); sys.exit(2)
