"""Independent check (plain Python, shares no code with olh-search) of the designs it saved.

usage: python3 verify_designs.py REDUCED.designs.txt [FULL.designs.txt]

1. Every design is checked with check.py (rearrangement of the levels, all pairs orthogonal).
2. For every design, all "c1 first" forms are built: for each column a and each sign, sort the
   rows by sign*a and sign-normalise the other columns.  The number of distinct forms over all
   designs is the number of cliques in the full graph; the number of distinct orbits is the
   number of designs up to row order, column order and column signs.
3. If FULL is given (designs from --mode full), the set of forms must equal that set exactly.
4. The designs in ../OLH.lean with the same number of runs must be among the forms.
"""
import sys, re, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from check import check

def read(path):
    out, cur = [], []
    for line in open(path):
        if line.strip():
            cur.append(list(map(int, line.split())))
        elif cur:
            out.append(cur); cur = []
    if cur: out.append(cur)
    return out

def norm(col):
    first = next(x for x in col if x != 0)
    return tuple(col) if first < 0 else tuple(-x for x in col)

def form(rows, a, sign):
    """Sort rows by sign * column a; return the other columns, sign-normalised, as a frozenset."""
    order = sorted(range(len(rows)), key=lambda r: sign * rows[r][a])
    k = len(rows[0])
    return frozenset(norm([rows[r][c] for r in order]) for c in range(k) if c != a)

def forms(rows):
    return frozenset(form(rows, a, s) for a in range(len(rows[0])) for s in (1, -1))

def identity_form(rows):
    assert [r[0] for r in rows] == sorted(r[0] for r in rows)
    return form(rows, 0, 1)

reduced = read(sys.argv[1])
n, k = len(reduced[0]), len(reduced[0][0])
for d in reduced:
    nn, kk, perm_ok, orth_ok, _ = check(d)
    assert (nn, kk) == (n, k) and perm_ok and orth_ok, "invalid design"
print(f"{sys.argv[1]}: {len(reduced)} designs, each {n} runs x {k} columns, all pass check.py")

orbits = {}
for d in reduced:
    orbits.setdefault(forms(d), []).append(d)
union = set().union(*orbits.keys())
sizes = sorted(len(o) for o in orbits)
print(f"distinct 'c1 first' forms (= cliques of size {k-1} in the full graph): {len(union)}")
print(f"designs up to row order, column order and column signs: {len(orbits)}"
      f"   (orbit sizes {min(sizes)}..{max(sizes)})")
assert all(identity_form(d) in union for d in reduced)

if len(sys.argv) > 2:
    full = read(sys.argv[2])
    for d in full:
        _, _, perm_ok, orth_ok, _ = check(d)
        assert perm_ok and orth_ok
    fullset = {identity_form(d) for d in full}
    print(f"{sys.argv[2]}: {len(full)} designs, {len(fullset)} distinct; "
          f"equal to the reconstructed set: {fullset == union}")
    assert fullset == union

src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'OLH.lean')).read()
m = re.search(r'def d%d : List \(List Int\) := \[(.*?)\n\]' % n, src, re.S)
if m:
    rows = [list(map(int, r.split(','))) for r in re.findall(r'\[([^\[\]]+)\]', m.group(1))]
    if n % 2:
        rows = [[x // 2 for x in r] for r in rows]  # OLH.lean stores twice the centred levels
    found = identity_form(rows) in union
    print(f"the OLH({n},{len(rows[0])}) in OLH.lean is among them: {found}")
    assert found
