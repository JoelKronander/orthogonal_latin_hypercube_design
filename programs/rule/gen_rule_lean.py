#!/usr/bin/env python3
"""Writes the Lean files for the design with 64 runs and 60 columns (designs/olh64_60_rule.txt, from cito.py):
lean/Designs/Run64/Design.lean (the design), lean/Designs/Run64/Part<i>.lean (five columns each: the levels,
and orthogonality to all other columns) and lean/Designs/Run64.lean (the statement).

usage:  python3 gen_rule_lean.py [lean folder]
"""
import os, sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..', '..')
lean = sys.argv[1] if len(sys.argv) > 1 else os.path.join(root, 'lean')
rows = [[int(x) for x in l.split()] for l in open(os.path.join(root, 'designs', 'olh64_60_rule.txt')) if l.strip()]
n, k = len(rows), len(rows[0])
assert (n, k) == (64, 60) and all(len(r) == k for r in rows)
G = 5           # columns per part file
CH = 8          # rows per definition
nm = f"rule{n}"
d = os.path.join(lean, 'Designs', f'Run{n}')
os.makedirs(d, exist_ok=True)
opts = ["namespace OLH", "", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", ""]
chunks = [rows[i:i + CH] for i in range(0, n, CH)]
T = ["import OLH", "",
     f"/-! {n} runs, {k} columns: a weighted sum of six contrasts of the 2^6 factorial in every column (script",
     "`programs/rule/cito.py`; written by `gen_rule_lean.py`). -/", ""] + opts
for c, ch in enumerate(chunks):
    T.append(f"def {nm}_{c} : List (List Int) := [\n" + ",\n".join("  [" + ", ".join(map(str, r)) + "]" for r in ch) + "]\n")
T.append(f"def {nm} : List (List Int) := " + " ++ ".join(f"{nm}_{c}" for c in range(len(chunks))) + "\n")
T.append(f"theorem {nm}_len : {nm}.length = {n} := by decide +kernel")
T.append(f"theorem {nm}_rows : ∀ r ∈ {nm}, r.length = {k} := by decide +kernel")
T += ["", "end OLH", ""]
open(os.path.join(d, "Design.lean"), "w").write("\n".join(T))
parts = [list(range(s, min(s + G, k))) for s in range(0, k, G)]
for pi, cols in enumerate(parts):
    T = [f"import Designs.Run{n}.Design", f"import Designs.Run{n}.Gram", "",
         f"/-! Columns {cols[0]} to {cols[-1]} of the design with {n} runs: the levels, and orthogonality to all other columns. -/",
         ""] + opts
    for j in cols:
        T.append(f"theorem {nm}_c{j} : (col {nm} {j}).Perm (levels {n}) := by decide +kernel")
        T.append(f"theorem {nm}_g{j} : rowOK (gramRow {nm} {j} {k}) {j} {k} = true := by decide +kernel")
    T += ["", "end OLH", ""]
    open(os.path.join(d, f"Part{pi}.lean"), "w").write("\n".join(T))
T = sorted(f"import Designs.Run{n}.Part{pi}" for pi in range(len(parts))) + ["", "/-!",
     f"# The design with {n} runs and {k} columns (Section 4.2)", "",
     f"`olh_{n}_{k}`: it is an orthogonal Latin hypercube.  The columns are checked one by one in",
     f"`Designs/Run{n}/Part0.lean` to `Part{len(parts) - 1}.lean`.", "-/", ""] + opts
T.append(f"theorem {nm}_cols : ∀ j, j < {k} → (col {nm} j).Perm (levels {n})")
for j in range(k): T.append(f"  | {j}, _ => {nm}_c{j}")
T.append(f"  | j + {k}, h => absurd h (by omega)")
T.append(f"theorem {nm}_orth : ∀ i, i < {k} → ∀ j, j < {k} → i ≠ j → dot (col {nm} i) (col {nm} j) = 0")
for i in range(k): T.append(f"  | {i}, _ => orth_of_rowOK {nm} {i} {k} {nm}_rows {nm}_g{i}")
T.append(f"  | i + {k}, h => absurd h (by omega)")
T.append(f"theorem olh_{n}_{k} : IsOLH {n} {k} {nm} := ⟨{nm}_len, {nm}_rows, {nm}_cols, {nm}_orth⟩")
T += ["", "end OLH", ""]
open(os.path.join(lean, 'Designs', f"Run{n}.lean"), "w").write("\n".join(T))
print("wrote Design.lean,", len(parts), f"part files and Run{n}.lean")
