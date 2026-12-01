#!/usr/bin/env python3
"""Writes lean/Designs/TwoCirculant52.lean and lean/Theorem2/Examples1_52.lean from designs/olh52_50.txt:
the design with 52 runs and 50 columns (two circulant blocks of order 25 and the border (11, 41), (41, -11)).
usage:  python3 gen_run52_lean.py"""
import os
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.join(here, '..', '..')
rows = [list(map(int, l.split())) for l in open(os.path.join(root, 'designs', 'olh52_50.txt')) if l.strip()]
n, k, q = 52, 50, 25
assert len(rows) == n and all(len(r) == k for r in rows)
a, b = rows[0][:q], rows[0][q:]
V = [rows[2 * q][0], rows[2 * q + 1][0]]; W = [rows[2 * q][q], rows[2 * q + 1][q]]
chunks = [rows[0:18], rows[18:36], rows[36:52]]
L = ["import OLH", "", "/-!", "# 52 runs, 50 columns",
     "",
     "Two circulant blocks of order 25 and a border of two rows,",
     f"   X = [A B; -Bᵀ Aᵀ; u r; r -u],  u = {V[0]}, r = {W[0]},",
     f"   a = {a},", f"   b = {b}.",
     "The rows are those of `designs/olh52_50.txt`; written by `programs/two_circulant/gen_run52_lean.py`.",
     "That it is an orthogonal Latin hypercube is proved in `Theorem2/Examples1_52.lean`, through",
     "Proposition 1.  Core Lean only.", "-/", "", "namespace OLH", ""]
for c, ch in enumerate(chunks):
    L.append(f"def m52_{c} : List (List Int) := [")
    L += ["  [" + ", ".join(map(str, r)) + "]" + ("," if i + 1 < len(ch) else "") for i, r in enumerate(ch)]
    L += ["]", ""]
L += ["/-- The design with 52 runs and 50 columns. -/", "def m52 : List (List Int) := m52_0 ++ m52_1 ++ m52_2", "", "end OLH", ""]
open(os.path.join(root, 'lean', 'Designs', 'TwoCirculant52.lean'), 'w').write("\n".join(L))
E = f'''import Designs.TwoCirculant52
import Theorem2.Proposition1

/-!
# The design of Proposition 1 with 52 runs

Written by `programs/two_circulant/gen_run52_lean.py`.  The sequences `a`, `b` (the two halves of the
first row) and the border `V`, `W`; the design equals `tcb q f a b V W`; and conditions (i), (ii), (iii)
of Proposition 1 hold, so `two_circulant` says that it is an orthogonal Latin hypercube.
-/

namespace OLHCirc

open OLH

/-- 52 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a52 : ℕ → ℤ := fun t => {a}.getD t 0
def b52 : ℕ → ℤ := fun t => {b}.getD t 0
def V52 : ℕ → ℤ := fun t => {V}.getD t 0
def W52 : ℕ → ℤ := fun t => {W}.getD t 0

/-- The design with 52 runs and 50 columns is the design of Proposition 1 for these sequences. -/
theorem m52_eq_tcb : m52 = tcb 25 2 a52 b52 V52 W52 := by decide +kernel

/-- Proposition 1 applies to it. -/
theorem m52_two_circulant : IsOLH 52 50 m52 := by
  rw [m52_eq_tcb]
  apply two_circulant 25 2 a52 b52 V52 W52
  all_goals decide +kernel

end OLHCirc
'''
open(os.path.join(root, 'lean', 'Theorem2', 'Examples1_52.lean'), 'w').write(E)
print("written; a =", a, "b =", b, "V =", V, "W =", W)
