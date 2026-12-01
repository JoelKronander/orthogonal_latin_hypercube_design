#!/usr/bin/env python3
"""Writes lean/Designs/TwoCirculant.lean: the designs from two circulant blocks with 15 to 29 runs, as lists
of rows in the integer scaling, from designs/all_designs.json.

usage:  python3 gen_two_circulant_lean.py [output file]
"""
import json, os, sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..', '..')
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(root, 'lean', 'Designs', 'TwoCirculant.lean')
D = {tuple(map(int, k.split(','))): v for k, v in json.load(open(os.path.join(root, 'designs', 'all_designs.json'))).items()}
RUNS = [15, 16, 17, 19, 20, 23, 24, 25, 27, 28, 29]


def levels(n):
    return list(range(-(n - 1), n, 2))


def check(X, n):
    k = len(X[0])
    assert len(X) == n and all(len(r) == k for r in X)
    cols = [[r[j] for r in X] for j in range(k)]
    assert all(sorted(c) == levels(n) for c in cols), n
    assert all(sum(a * b for a, b in zip(cols[i], cols[j])) == 0 for i in range(k) for j in range(i)), n


best = {}
for (n, k), v in D.items():
    if n in RUNS and (n not in best or k > best[n][0]):
        best[n] = (k, v['X'], v['kind'])

src = '''import OLH

/-!
# The designs from two circulant blocks with 15 to 29 runs

The designs of Theorem 2 (a) for 16, 28 and 29 runs (`m16`, `m28`, `m29`) and the eight further designs
of Section 4.1 for 15, 17, 19, 20, 23, 24, 25 and 27 runs, as lists of rows in the integer scaling.
That they are orthogonal Latin hypercubes is proved in `Theorem2/Examples1.lean`, through
Proposition 1.  The designs with 40 runs are in `Designs/TwoCirculant40.lean` and the three files next
to it.  Written by `programs/two_circulant/gen_two_circulant_lean.py`.  Core Lean only.
-/

namespace OLH

'''
for n in RUNS:
    k, X, kind = best[n]
    check(X, n)
    assert kind == 'two circulant blocks and a border', (n, kind)
    rows = ",\n".join("  [" + ", ".join(str(int(v)) for v in r) + "]" for r in X)
    src += "/-- %d runs, %d columns (%s). -/\ndef m%d : List (List Int) := [\n%s\n]\n\n" % (n, k, kind, n, rows)
src += "end OLH\n"
open(out, 'w').write(src)
print('wrote', out, {n: best[n][0] for n in RUNS})
