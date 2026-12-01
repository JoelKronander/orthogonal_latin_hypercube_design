"""Writes lean/Theorem2/Examples1.lean and Examples1_40.lean: the designs from two circulant blocks (15 to 29
runs, and the four designs with 40 runs) are designs of Proposition 1.  Each design equals `tcb q f a b V W`
for its sequences, and conditions (i), (ii), (iii) of the proposition hold.

usage:  python3 gen_examples1.py [lean folder] [output folder]"""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
lean = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, '..', '..', 'lean')
out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(lean, 'Theorem2')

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

/-- The design with {n} runs and {k} columns is the design of Proposition 1 for these sequences. -/
theorem {name}_eq_tcb : {name} = tcb {q} {f} a{tag} b{tag} V{tag} W{tag} := by decide +kernel

/-- Proposition 1 applies to it. -/
theorem {name}_two_circulant : IsOLH {n} {k} {name} := by
  rw [{name}_eq_tcb]
  apply two_circulant {q} {f} a{tag} b{tag} V{tag} W{tag}
  all_goals decide +kernel
'''

HEAD1 = '''import Designs.TwoCirculant
import Theorem2.Proposition1

/-!
# The designs of Proposition 1 with 15 to 29 runs

Written by `programs/two_circulant/gen_examples1.py`.  For each design: the sequences `a`, `b`
(the two halves of its first row) and the border `V`, `W`; the design equals `tcb q f a b V W`; and
conditions (i), (ii), (iii) of Proposition 1 hold, so `two_circulant` says that it is an orthogonal
Latin hypercube.
-/

namespace OLHCirc

open OLH
'''
HEAD40 = '''import Designs.TwoCirculant40
import Designs.TwoCirculant40b
import Designs.TwoCirculant40c
import Designs.TwoCirculant40d
import Theorem2.Proposition1

/-!
# The designs of Proposition 1 with 40 runs

Written by `programs/two_circulant/gen_examples1.py`.  For each of the four designs: the sequences
`a`, `b` (the two halves of its first row) and the border `V`, `W`; the design equals
`tcb q f a b V W`; and conditions (i), (ii), (iii) of Proposition 1 hold, so `two_circulant` says that
it is an orthogonal Latin hypercube.
-/

namespace OLHCirc

open OLH
'''
many = open(lean + "/Designs/TwoCirculant.lean").read()
s = HEAD1
for n, k in [(15, 10), (16, 14), (17, 10), (19, 14), (20, 10), (23, 18), (24, 18), (25, 18), (27, 22),
             (28, 26), (29, 26)]:
    s += block(str(n), f"m{n}", n, k, lists(many, f"m{n}"))
s += "\nend OLHCirc\n"
open(out + "/Examples1.lean", "w").write(s)
s = HEAD40
for suf in ["", "b", "c", "d"]:
    src = open(lean + f"/Designs/TwoCirculant40{suf}.lean").read()
    M40 = lists(src, f"m40{suf}_0") + lists(src, f"m40{suf}_1") + lists(src, f"m40{suf}_2")
    s += block("40" + suf, "m40" + suf, 40, 38, M40)
s += "\nend OLHCirc\n"
open(out + "/Examples1_40.lean", "w").write(s)
print("written")
