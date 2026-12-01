"""Writes lean/Theorem2/Examples2.lean: the 27 designs from four circulant blocks of the paper are designs of
Proposition 2.  Each design equals `gs q f z a b c d k0 k1 k2 k3` for its sequences and border, and
conditions (i), (ii), (iii) of the proposition hold.

usage:  python3 gen_examples2.py [designs_fc.json] [output folder]"""
import json, os, sys
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..', '..')
D = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(root, 'designs', 'designs_fc.json')))
out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(root, 'lean', 'Theorem2')
# 25 and 29 runs: the paper uses the designs from two circulant blocks, which have more columns.
D = [e for e in D if e["n"] not in (25, 29)]

def gs(q, f, z, a, b, c, d, K):
    A = lambda x, l, i: x[(l + q - i) % q]
    R = lambda x, l, i: x[(q - 1 - l + q - i) % q]
    S = lambda x, l, i: x[(i + (l + 1)) % q]
    rg = range(q); rows = []
    for i in rg: rows.append([A(a, l, i) for l in rg] + [R(b, l, i) for l in rg] + [R(c, l, i) for l in rg] + [R(d, l, i) for l in rg])
    for i in rg: rows.append([-R(b, l, i) for l in rg] + [A(a, l, i) for l in rg] + [S(d, l, i) for l in rg] + [-S(c, l, i) for l in rg])
    for i in rg: rows.append([-R(c, l, i) for l in rg] + [-S(d, l, i) for l in rg] + [A(a, l, i) for l in rg] + [S(b, l, i) for l in rg])
    for i in rg: rows.append([-R(d, l, i) for l in rg] + [S(c, l, i) for l in rg] + [-S(b, l, i) for l in rg] + [A(a, l, i) for l in rg])
    for r in range(f): rows.append(sum(([K[r][j]] * q for j in range(4)), []))
    for r in range(z): rows.append([0] * (4 * q))
    return rows

fl = lambda v: "[" + ", ".join(str(x) for x in v) + "]"
T = ["import " + "\nimport ".join(f"Designs.FourCirculant.Run{e['n']}" for e in D), "import Theorem2.Proposition2", "", "/-!",
     "# The designs of Proposition 2", "",
     f"Written by `programs/four_circulant/gen_examples2.py`.  For each of the {len(D)} designs: its four",
     "sequences and the four columns of its border (in the integer scaling); the design equals",
     "`gs q f z a b c d k0 k1 k2 k3`; and conditions (i), (ii), (iii) of Proposition 2 hold, so",
     "`four_circulant` says that it is an orthogonal Latin hypercube.", "-/", "",
     "set_option maxRecDepth 100000", "", "namespace OLHCirc", "", "open OLH", ""]
for e in D:
    n, k, q = e["n"], e["k"], e["block_order"]
    sc = 2 if n % 2 == 1 else 1                       # Lean levels are 2i - (n - 1)
    a, b, c, d = [[sc * v for v in s] for s in e["sequences"]]
    K = [[sc * v for v in r] for r in e["border"]]
    f = len(K); z = n - 4 * q - f
    rows = [[sc * v for v in r] for r in e["rows"]]
    assert gs(q, f, z, a, b, c, d, K) == rows and k == 4 * q and z in (0, 1), n
    rho = sum(K[r][0] ** 2 for r in range(f))
    t = str(n)
    args = f"sa{t} sb{t} sc{t} sd{t} k{t}_0 k{t}_1 k{t}_2 k{t}_3"
    T.append(f"/-- {n} runs: the four sequences and the four columns of the border. -/")
    for nm, s in zip("abcd", (a, b, c, d)):
        T.append(f"def s{nm}{t} : ℕ → ℤ := fun t => {fl(s)}.getD t 0")
    for j in range(4):
        T.append(f"def k{t}_{j} : ℕ → ℤ := fun r => {fl([K[r][j] for r in range(f)])}.getD r 0")
    T += ["", f"theorem fc{t}_eq_gs : fc{t} = gs {q} {f} {z} {args} := by decide +kernel", "",
          f"theorem olh_{n}_{k}_four_circulant : IsOLH {n} {k} fc{t} := by",
          f"  rw [fc{t}_eq_gs]",
          f"  apply four_circulant {q} {f} {z} {args} {rho}",
          "  all_goals decide +kernel", ""]
T += ["end OLHCirc", ""]
open(out + "/Examples2.lean", "w").write("\n".join(T))
print("written", len(D), "designs")
