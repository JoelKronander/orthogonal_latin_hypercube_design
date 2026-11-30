#!/usr/bin/env python3
"""Write a Lean 4 file that states and proves that a design found by sieve.c is an orthogonal Latin hypercube.

usage:  python3 gen_lean.py olh40_38_1.json OLH40.lean

The file imports OLH_upper (and with it OLH), so it must be compiled next to those files:
    LEAN_PATH=. lean -o OLH40.olean OLH40.lean
The proof is `decide +kernel`: the Lean kernel evaluates the definition on the literal matrix.
"""
import sys, json


def main():
    d = json.load(open(sys.argv[1]))
    n, k, rows = d["n"], d["k"], d["rows"]
    assert len(rows) == n and all(len(r) == k for r in rows)
    name = "m%d" % n
    chunks = [rows[i:i + 16] for i in range(0, n, 16)]
    out = []
    out.append("import OLH_upper\n")
    out.append("/-!\n%d runs, %d columns: two circulant blocks of order %d and a border of two rows,\n"
               "   X = [A B; -Bᵀ Aᵀ; u r; r -u],  u = %d, r = %d,\n   a = %s,\n   b = %s.\n"
               "Found by the search `sieve.c`.  Core Lean 4 only; no `sorry`, no `native_decide`.\n-/\n"
               % (n, k, (n - 2) // 2, d["u"], d["r"], d["a"], d["b"]))
    out.append("namespace OLH\n")
    out.append("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    parts = []
    for i, ch in enumerate(chunks):
        pn = "%s_%d" % (name, i)
        parts.append(pn)
        out.append("def %s : List (List Int) := [\n%s\n]\n" % (pn, ",\n".join("  [" + ", ".join(str(v) for v in r) + "]" for r in ch)))
    out.append("/-- %d runs, %d columns. -/\ndef %s : List (List Int) := %s\n" % (n, k, name, " ++ ".join(parts)))
    out.append("theorem olh_%d_%d : IsOLH %d %d %s := by unfold IsOLH; decide +kernel\n" % (n, k, n, k, name))
    if n % 4 == 0 and k == n - 2:
        out.append("/-- **The largest number of columns for %d runs is exactly %d.** -/\n"
                   "theorem kstar_%d : (∃ D : List (List Int), IsOLH %d %d D) ∧ ¬ ∃ D : List (List Int), IsOLH %d %d D :=\n"
                   "  ⟨⟨%s, olh_%d_%d⟩, fun ⟨D, h⟩ => no_saturated_of_four_dvd %d (by omega) (by decide) D h⟩\n"
                   % (n, k, n, n, k, n, n - 1, name, n, k, n))
    out.append("end OLH\n")
    out.append("#print axioms OLH.olh_%d_%d\n" % (n, k))
    if n % 4 == 0 and k == n - 2:
        out.append("#print axioms OLH.kstar_%d\n" % n)
    open(sys.argv[2], "w").write("\n".join(out))
    print("wrote", sys.argv[2])


if __name__ == "__main__":
    main()
