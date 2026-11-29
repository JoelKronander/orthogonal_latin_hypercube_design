"""Writes the Lean file that shows that the 29 designs from four circulant blocks (Theorem 5 and
Appendix A) are designs of Proposition 5: each design equals `gs q f z a b c d k0 k1 k2 k3` for its
sequences and border, and conditions (i), (ii), (iii) of the proposition hold.
Usage: python3 gen_prop5_examples.py <designs_fc.json> <out folder>"""
import json, sys
D = json.load(open(sys.argv[1])); out = sys.argv[2]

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
T = ["import " + "\nimport ".join(f"FC{e['n']}_d" for e in D), "import OLH_circulant4", "", "/-!",
     "# The designs from four circulant blocks are designs of Proposition 5", "",
     "Written by `programs/four_circulant/gen_prop5_examples.py`.  For each of the 29 designs: its four",
     "sequences and the four columns of its border (in the integer scaling); the design equals",
     "`gs q f z a b c d k0 k1 k2 k3`; and conditions (i), (ii), (iii) of Proposition 5 hold, so `prop5`",
     "gives the design again.", "", "No `sorry`, no `native_decide`.", "-/", "",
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
    args = f"a{t} b{t} c{t} d{t} k{t}_0 k{t}_1 k{t}_2 k{t}_3"
    T.append(f"/-- {n} runs: the four sequences and the four columns of the border. -/")
    for nm, s in zip("abcd", (a, b, c, d)):
        T.append(f"def {nm}{t} : ℕ → ℤ := fun t => {fl(s)}.getD t 0")
    for j in range(4):
        T.append(f"def k{t}_{j} : ℕ → ℤ := fun r => {fl([K[r][j] for r in range(f)])}.getD r 0")
    T += ["", f"theorem fc{t}_eq_gs : fc{t} = gs {q} {f} {z} {args} := by decide +kernel", "",
          f"theorem olh_{n}_{k}_prop5 : IsOLH {n} {k} fc{t} := by",
          f"  rw [fc{t}_eq_gs]",
          f"  apply prop5 {q} {f} {z} {args} {rho}",
          "  all_goals decide +kernel", "", f"#print axioms olh_{n}_{k}_prop5", ""]
T += ["end OLHCirc", ""]
open(out + "/OLH_prop5_examples.lean", "w").write("\n".join(T))
print("written", len(D), "designs")
