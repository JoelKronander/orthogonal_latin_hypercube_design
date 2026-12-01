#!/usr/bin/env python3
"""Writes lean/Designs/FourCirculant/Run<n>.lean for the designs from four circulant blocks of the paper, from
designs/designs_fc.json: each design as a list of rows in the integer scaling.

usage:  python3 gen_fc_lean.py [output directory]
"""
import json, os, sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..', '..')
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(root, 'lean', 'Designs', 'FourCirculant')
# 25 and 29 runs: the paper uses the designs from two circulant blocks, which have more columns.
SKIP = {25, 29}
CH = 14
for d in json.load(open(os.path.join(root, 'designs', 'designs_fc.json'))):
    n, k, q = d["n"], d["k"], d["block_order"]
    if n in SKIP:
        continue
    rows = d["rows"]
    if n % 2 == 1:
        rows = [[2 * v for v in r] for r in rows]      # the levels in Lean are 2i - (n - 1)
    assert len(rows) == n and all(len(r) == k for r in rows) and k == 4 * q
    nb = n - 4 * q
    nm = f"fc{n}"
    chunks = [rows[i:i + CH] for i in range(0, n, CH)]
    T = ["import OLH", "",
         f"/-! {n} runs, {k} columns: four circulant blocks of order {q} in the Goethals–Seidel array, bordered by",
         f"{nb} rows that are constant on each block (scripts `fc2.py`, `border8.py`, `mitm.c` in",
         "`programs/four_circulant`).  Written by `gen_fc_lean.py`.  That it is an orthogonal Latin hypercube is",
         "proved in `Theorem2/Examples2.lean`, through Proposition 2. -/", "",
         "namespace OLH", "", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", ""]
    for c, ch in enumerate(chunks):
        T.append(f"def {nm}_{c} : List (List Int) := [\n" + ",\n".join("  [" + ", ".join(map(str, r)) + "]" for r in ch) + "]\n")
    T.append(f"def {nm} : List (List Int) := " + " ++ ".join(f"{nm}_{c}" for c in range(len(chunks))) + "\n")
    T += ["end OLH", ""]
    open(os.path.join(out, f"Run{n}.lean"), "w").write("\n".join(T))
    print("wrote", f"Run{n}.lean")
