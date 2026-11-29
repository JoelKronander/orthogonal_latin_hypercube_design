"""Checks every design file of this folder with exact integer arithmetic.

    python3 check_designs.py

A design passes when every column is a rearrangement of the n levels and every two different columns
have inner product 0.  Two level conventions are accepted: the integer scaling -(n-1), -(n-3), ..., n-1
(twice the centred levels) for any n, and for odd n also the centred levels -(n-1)/2, ..., (n-1)/2.

For designs_fc.json the script also rebuilds each design from its four sequences and its border by the
formulas of Section 4.5 of the paper and compares the result with the rows stored in the file.
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))

def is_olh(rows):
    n, k = len(rows), len(rows[0])
    if any(len(r) != k for r in rows): return False
    cols = list(zip(*rows))
    doubled = list(range(-(n - 1), n, 2))
    plain = list(range(-(n - 1) // 2, (n - 1) // 2 + 1)) if n % 2 else None
    perm = all(sorted(c) == doubled for c in cols) or (plain is not None and all(sorted(c) == plain for c in cols))
    orth = all(sum(x * y for x, y in zip(cols[i], cols[j])) == 0 for i in range(k) for j in range(i + 1, k))
    return perm and orth

def read_txt(path):
    """Blocks of rows of integers; any other line ends a block."""
    designs, cur = [], []
    for line in open(path):
        s = line.strip()
        if s and re.fullmatch(r'[-\d\s,]+', s):
            cur.append([int(v) for v in s.replace(',', ' ').split()])
        elif cur:
            designs.append(cur); cur = []
    if cur: designs.append(cur)
    return designs

def circ(a):
    q = len(a); return [[a[(j - i) % q] for j in range(q)] for i in range(q)]
def tr(M): return [list(r) for r in zip(*M)]
def neg(M): return [[-x for x in r] for r in M]
def mul(A, B): return [[sum(A[i][l] * B[l][j] for l in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def four_circulant(e):
    """The design of Proposition 5 from the sequences a, b, c, d and the border K."""
    n, q = e['n'], e['block_order']
    a, b, c, d = e['sequences']
    A, B, C, D = circ(a), circ(b), circ(c), circ(d)
    R = [[1 if i + j == q - 1 else 0 for j in range(q)] for i in range(q)]
    BR, CR, DR = mul(B, R), mul(C, R), mul(D, R)
    BtR, CtR, DtR = mul(tr(B), R), mul(tr(C), R), mul(tr(D), R)
    blocks = [[A, BR, CR, DR], [neg(BR), A, DtR, neg(CtR)], [neg(CR), neg(DtR), A, BtR], [neg(DR), CtR, neg(BtR), A]]
    rows = [sum((M[i] for M in br), []) for br in blocks for i in range(q)]
    rows += [sum(([v] * q for v in kr), []) for kr in e['border']]
    if len(rows) == n - 1: rows.append([0] * (4 * q))        # the row of zeros of the designs with an even border
    return rows

bad = 0
def report(name, rows, extra=''):
    global bad
    ok = is_olh(rows)
    bad += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {len(rows)} runs, {len(rows[0])} columns{extra}")

for fn in sorted(os.listdir(HERE)):
    p = os.path.join(HERE, fn)
    if fn.endswith('.txt'):
        ds = read_txt(p)
        for i, rows in enumerate(ds):
            report(fn if len(ds) == 1 else f"{fn} [{i + 1}]", rows)
    elif fn == 'designs_fc.json':
        for e in json.load(open(p)):
            rebuilt = four_circulant(e)
            same = rebuilt == e['rows']
            bad += not same
            report(f"{fn} n = {e['n']}", e['rows'], f"; {e['border_rows']} border rows; rebuilt from the sequences: {'identical' if same else 'DIFFERENT'}")
    elif fn == 'all_designs.json':
        for key, v in sorted(json.load(open(p)).items(), key=lambda t: tuple(map(int, t[0].split(',')))):
            report(f"{fn} {key} ({v['kind']})", v['X'])
print('ALL DESIGNS PASS' if not bad else f'{bad} FAILURES')
sys.exit(1 if bad else 0)
