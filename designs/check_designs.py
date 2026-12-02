"""Checks the designs of this folder with exact integer arithmetic.

    python3 check_designs.py

1. Every design: every column is a rearrangement of the n levels, and every two different columns have
   inner product 0.  This is the definition of an orthogonal Latin hypercube in Section 2 of the paper.
2. The designs from circulant blocks: each is rebuilt from its sequences and its border in sequences.txt
   by the formula of Proposition 1 of the paper, or as the Goethals-Seidel array of four circulant blocks,
   and the result is compared with the design.
3. The table of README.md, column "Our designs": for every row there is a design with these numbers of
   runs and columns.

The script needs Python 3 only.  It stops with exit status 1 if any check fails.
"""
import ast, os, re, sys
from designs import HERE, text_files, four_circulant_file, integer_scaling

# The table of README.md, column "Our designs": (runs, columns)
TABLE2 = [(11, 8), (15, 10), (16, 14), (17, 12), (19, 14), (20, 12), (21, 12), (23, 18), (24, 18), (25, 18),
          (27, 22), (28, 26), (29, 26), (31, 24), (32, 28), (33, 28), (35, 28), (36, 28), (37, 28), (39, 32),
          (40, 38), (41, 36), (43, 36), (44, 36), (45, 36), (47, 40), (48, 40), (49, 40), (51, 44), (52, 50),
          (53, 44), (55, 48), (56, 52), (57, 52), (59, 48), (60, 52), (61, 52), (64, 60), (128, 124),
          (256, 254), (512, 508)]

def is_olh(rows):
    """The definition.  The levels may be in the integer scaling or, for odd n, centred."""
    n, k = len(rows), len(rows[0])
    if any(len(r) != k for r in rows): return False
    cols = list(zip(*rows))
    doubled = list(range(-(n - 1), n, 2))
    centred = list(range(-(n - 1) // 2, (n - 1) // 2 + 1)) if n % 2 else None
    latin = all(sorted(c) == doubled for c in cols) or (centred is not None and all(sorted(c) == centred for c in cols))
    orthogonal = all(sum(x * y for x, y in zip(cols[i], cols[j])) == 0 for i in range(k) for j in range(i + 1, k))
    return latin and orthogonal

def two_circulant(q, a, b, border):
    """Proposition 1: (A, B) over (-B^T, A^T) over the border rows (v, w)."""
    rows = [[a[(j - i) % q] for j in range(q)] + [b[(j - i) % q] for j in range(q)] for i in range(q)]
    rows += [[-b[(i - j) % q] for j in range(q)] + [a[(i - j) % q] for j in range(q)] for i in range(q)]
    rows += [[v] * q + [w] * q for v, w in border]
    return rows

def four_circulant(n, q, a, b, c, d, K):
    """Four circulant blocks: the Goethals-Seidel array of A, B, C, D over the border rows, and a row of zeros
    when one run is left."""
    circ = lambda x: [[x[(j - i) % q] for j in range(q)] for i in range(q)]
    tr = lambda M: [list(r) for r in zip(*M)]
    neg = lambda M: [[-v for v in r] for r in M]
    rev = lambda M: [r[::-1] for r in M]                      # M R, with R the back-identity
    A, B, C, D = circ(a), circ(b), circ(c), circ(d)
    BR, CR, DR, BtR, CtR, DtR = rev(B), rev(C), rev(D), rev(tr(B)), rev(tr(C)), rev(tr(D))
    blocks = [[A, BR, CR, DR], [neg(BR), A, DtR, neg(CtR)], [neg(CR), neg(DtR), A, BtR], [neg(DR), CtR, neg(BtR), A]]
    rows = [sum((M[i] for M in br), []) for br in blocks for i in range(q)]
    rows += [sum(([v] * q for v in kr), []) for kr in K]
    if len(rows) == n - 1: rows.append([0] * (4 * q))
    return rows

def read_sequences():
    """The entries of sequences.txt: dictionaries with n, k, q, a, b, border (two blocks) or a, b, c, d, K."""
    out, cur = [], None
    for line in open(os.path.join(HERE, 'sequences.txt')):
        m = re.match(r'n = (\d+), k = (\d+), q = (\d+)', line)
        if m:
            cur = {'n': int(m.group(1)), 'k': int(m.group(2)), 'q': int(m.group(3))}; out.append(cur)
            continue
        m = re.match(r'\s+(a|b|c|d|border|K) = (.*)', line)
        if m and cur is not None:
            cur[m.group(1)] = [list(x) if isinstance(x, tuple) else x for x in ast.literal_eval(m.group(2))]
    return out

bad = 0
def report(ok, text):
    global bad
    bad += not ok
    print(('ok   ' if ok else 'FAIL ') + text)

if __name__ == '__main__':
    have = {}                                                 # (n, k) -> names
    print('1. The definition')
    files = dict(text_files())
    for name, rows in files.items():
        report(is_olh(rows), f'{name}: {len(rows)} runs, {len(rows[0])} columns')
        have.setdefault((len(rows), len(rows[0])), []).append(name)
    fc = {(e['n'], e['k']): e for e in four_circulant_file()}
    for (n, k), e in fc.items():
        report(is_olh(e['rows']) and len(e['rows']) == n and len(e['rows'][0]) == k,
               f'designs_fc.json: {n} runs, {k} columns, {e["border_rows"]} border rows')
        have.setdefault((n, k), []).append('designs_fc.json')

    print('2. The designs from circulant blocks, rebuilt from sequences.txt')
    seen = set()
    for s in read_sequences():
        n, k, q = s['n'], s['k'], s['q']
        sc = 2 if n % 2 else 1                                # for odd n the sequences are centred levels
        dbl = lambda x: [sc * v for v in x]
        if 'border' in s:
            built = two_circulant(q, dbl(s['a']), dbl(s['b']), [dbl(r) for r in s['border']])
            name = f'olh{n}_{k}'; stored = integer_scaling(files[name]); seen.add(name)
            report(k == 2 * q and built == stored, f'{name}: two circulant blocks of order {q}, {len(s["border"])} border rows')
        else:
            built = four_circulant(n, q, dbl(s['a']), dbl(s['b']), dbl(s['c']), dbl(s['d']), [dbl(r) for r in s['K']])
            e = fc[(n, k)]; seen.add((n, k))
            own = four_circulant(n, q, *e['sequences'], e['border'])
            report(k == 4 * q and built == integer_scaling(e['rows']) and own == e['rows'] and q == e['block_order'],
                   f'designs_fc.json {n},{k}: four circulant blocks of order {q}, {len(s["K"])} border rows')
    for name in ('olh16_14_2', 'olh28_26_2', 'olh40_38_2', 'olh40_38_3', 'olh40_38_4', 'olh40_38_5'):   # the designs from the search of sieve.c, not in sequences.txt
        X = files[name]; q = len(X[0]) // 2
        built = two_circulant(q, X[0][:q], X[0][q:], [(r[0], r[q]) for r in X[2 * q:]])
        report(built == X, f'{name}: two circulant blocks of order {q}, {len(X) - 2 * q} border rows (its own first row and border)')
        seen.add(name)
    rest = sorted(name for name in files if name not in seen and not name.endswith('_rule') and name not in ('olh5_2', 'olh7_3', 'olh11_8', 'olh12_8', 'olh13_8'))
    report(not rest and all(key in seen for key in fc), 'every design from circulant blocks has its sequences in sequences.txt' + (f' (missing: {rest})' if rest else ''))
    report(len({tuple(map(tuple, files[x])) for x in ('olh40_38', 'olh40_38_2', 'olh40_38_3', 'olh40_38_4', 'olh40_38_5')}) == 5
           and files['olh28_26'] != files['olh28_26_2'] and files['olh16_14'] != files['olh16_14_2'],
           'the five designs with 40 runs and 38 columns are different, and so are the two with 28 runs and the two with 16 runs')

    print('3. The table of README.md, column "Our designs"')
    missing = [p for p in TABLE2 if p not in have]
    report(not missing, f'{len(TABLE2)} rows of the table, each with a design in this folder' + (f' (missing: {missing})' if missing else ''))

    print(f'{len(files) + len(fc)} designs.  ' + ('ALL CHECKS PASS' if not bad else f'{bad} FAILURES'))
    sys.exit(1 if bad else 0)
