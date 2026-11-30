"""Writes the two Lean files that show that the designs of Theorem 3 (16, 28, 29 and 40 runs) and the
eight further designs from two circulant blocks (15 to 27 runs) are designs of Proposition 2: each design equals `tcb q f a b V W` for its sequences, and conditions
(i), (ii), (iii) of the proposition hold.  Usage: python3 gen_prop2_examples.py <lean folder> <out folder>"""
import re, sys
lean, out = sys.argv[1], sys.argv[2]

def lists(src, name):
    m = re.search(r"def " + name + r" : List \(List Int\) := \[(.*?)\n\]", src, flags=re.S)
    return [[int(v) for v in r.split(',')] for r in re.findall(r"\[([^\[\]]*)\]", m.group(1))]

def block(tag, name, n, k, M):
    q = k // 2; f = n - 2 * q
    a, b = M[0][:q], M[0][q:]
    V = [M[2 * q + r][0] for r in range(f)]; W = [M[2 * q + r][q] for r in range(f)]
    X = [[a[(j - i) % q] for j in range(q)] + [b[(j - i) % q] for j in range(q)] for i in range(q)]
    X += [[-b[(i - j) % q] for j in range(q)] + [a[(i - j) % q] for j in range(q)] for i in range(q)]
    X += [[V[r]] * q + [W[r]] * q for r in range(f)]
    assert X == M, name
    fl = lambda v: "[" + ", ".join(str(x) for x in v) + "]"
    return f'''
/-- {n} runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a{tag} : ℕ → ℤ := fun t => {fl(a)}.getD t 0
def b{tag} : ℕ → ℤ := fun t => {fl(b)}.getD t 0
def V{tag} : ℕ → ℤ := fun t => {fl(V)}.getD t 0
def W{tag} : ℕ → ℤ := fun t => {fl(W)}.getD t 0

/-- The design with {n} runs and {k} columns is the design of Proposition 2 for these sequences. -/
theorem {name}_eq_tcb : {name} = tcb {q} {f} a{tag} b{tag} V{tag} W{tag} := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem {name}_prop2 : IsOLH {n} {k} {name} := by
  rw [{name}_eq_tcb]
  apply prop2 {q} {f} a{tag} b{tag} V{tag} W{tag}
  all_goals decide +kernel

#print axioms {name}_prop2
'''

head = '''import {imp}
import OLH_circulant

/-!
# The designs from two circulant blocks are designs of Proposition 2{which}

Written by `programs/two_circulant/gen_prop2_examples.py`.  For each design: the sequences `a`, `b`
(the two halves of its first row) and the border `V`, `W`; the design equals `tcb q f a b V W`; and
conditions (i), (ii), (iii) of Proposition 2 hold, so `prop2` gives the design again.

No `sorry`, no `native_decide`.
-/

namespace OLHCirc

open OLH
'''
many = open(lean + "/OLH_many.lean").read()
s = head.format(imp="OLH_many", which=", and so are the eight further designs: 15 to 29 runs")
for n, k in [(15, 10), (16, 14), (17, 10), (19, 14), (20, 10), (23, 18), (24, 18), (25, 18), (27, 22),
             (28, 26), (29, 26)]:
    s += block(str(n), f"m{n}", n, k, lists(many, f"m{n}"))
s += "\nend OLHCirc\n"
open(out + "/OLH_prop2_examples.lean", "w").write(s)
s = head.format(imp="OLH40\nimport OLH40_b\nimport OLH40_c\nimport OLH40_d", which=": the four designs with 40 runs")
for suf in ["", "b", "c", "d"]:
    src = open(lean + f"/OLH40{'_' + suf if suf else ''}.lean").read()
    M40 = lists(src, f"m40{suf}_0") + lists(src, f"m40{suf}_1") + lists(src, f"m40{suf}_2")
    s += block("40" + suf, "m40" + suf, 40, 38, M40)
s += "\nend OLHCirc\n"
open(out + "/OLH_prop2_40.lean", "w").write(s)
print("written")
