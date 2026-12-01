#!/usr/bin/env python3
"""Writes lean/Designs/TwoCirculant40.lean and TwoCirculant40b/c/d.lean: the four designs with 40 runs and
38 columns found by sieve.c, from designs/olh40_38.txt and olh40_38_2/3/4.txt.

usage:  python3 gen_run40_lean.py [output directory]
"""
import os, sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..', '..')
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(root, 'lean', 'Designs')
FILES = [('', 'olh40_38.txt', 'the design of Theorem 2 (a)'), ('b', 'olh40_38_2.txt', 'a second design'),
         ('c', 'olh40_38_3.txt', 'a third design'), ('d', 'olh40_38_4.txt', 'a fourth design')]
n, k, q = 40, 38, 19

for suf, fn, title in FILES:
    rows = [[int(x) for x in l.split()] for l in open(os.path.join(root, 'designs', fn)) if l.strip()]
    assert len(rows) == n and all(len(r) == k for r in rows)
    a, b = rows[0][:q], rows[0][q:]
    u, r = rows[2 * q][0], rows[2 * q][q]
    assert rows[2 * q] == [u] * q + [r] * q and rows[2 * q + 1] == [r] * q + [-u] * q
    for i in range(q):          # rows (A, B) and (-Bᵀ, Aᵀ) of the two circulant blocks
        assert rows[i] == [a[(j - i) % q] for j in range(q)] + [b[(j - i) % q] for j in range(q)]
        assert rows[q + i] == [-b[(i - j) % q] for j in range(q)] + [a[(i - j) % q] for j in range(q)]
    name = 'm40' + suf
    chunks = [rows[i:i + 16] for i in range(0, n, 16)]
    T = ["import OLH\n"]
    T.append("/-!\n# %d runs, %d columns: %s\n\nTwo circulant blocks of order %d and a border of two rows,\n"
             "   X = [A B; -Bᵀ Aᵀ; u r; r -u],  u = %d, r = %d,\n   a = %s,\n   b = %s.\n"
             "Found by the search `programs/two_circulant/sieve.c`; written by `gen_run40_lean.py` in the same folder.\n"
             "That it is an orthogonal Latin hypercube is proved in `Theorem2/Examples1_40.lean`, through\n"
             "Proposition 1.  Core Lean only.\n-/\n" % (n, k, title, q, u, r, a, b))
    T.append("namespace OLH\n")
    T.append("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    parts = []
    for i, ch in enumerate(chunks):
        pn = "%s_%d" % (name, i)
        parts.append(pn)
        T.append("def %s : List (List Int) := [\n%s\n]\n" % (pn, ",\n".join("  [" + ", ".join(str(v) for v in r_) + "]" for r_ in ch)))
    T.append("/-- %d runs, %d columns. -/\ndef %s : List (List Int) := %s\n" % (n, k, name, " ++ ".join(parts)))
    T.append("end OLH\n")
    p = os.path.join(out, 'TwoCirculant40%s.lean' % suf)
    open(p, "w").write("\n".join(T))
    print("wrote", p)
