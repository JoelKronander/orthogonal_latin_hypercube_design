"""Space-filling and second-order measures of every design of this folder.

    python3 metrics.py            # computes the measures and writes METRICS.md
    python3 metrics.py --check    # computes them again and compares with METRICS.md
    python3 metrics.py olh28_26   # prints the measures of the designs whose name contains olh28_26

Every design of this folder is an orthogonal Latin hypercube (check_designs.py), so its columns are
uncorrelated.  This program says how well its runs fill the space.  For a design with n runs and k columns:

distance    The smallest squared Euclidean distance between two runs, divided by the bound 2kS/n of
            Theorem 5 of the paper, S = n(n^2 - 1)/3.  No orthogonal Latin hypercube with k <= n - 2 columns
            exceeds 1, and 1 means that the bound is attained.  Exact integer arithmetic.
L1          The smallest L1 distance between two runs, divided by the average L1 distance k(n + 1)/3 between
            two runs (levels 1, ..., n), which is the same for every Latin hypercube.  At most 1.
MaxPro      The maximum projection criterion of Joseph, Gul and Ba (2015, Biometrika 102, 371-380), with the
            design scaled to the centres of the cells of the unit cube:
                ( mean over the pairs of runs of  1 / product over the columns of (x_il - x_jl)^2 ) ^ (1/k).
            Smaller is better.  "ratio" divides it by the median of the same criterion for random Latin
            hypercubes of the same size (1000 of them up to 64 runs, 200 up to 128, 50 up to 256, 20 above),
            so a ratio below 1 is better than a random Latin hypercube.  With other random draws the ratio
            moves by about 1%.
second      The largest absolute correlation between a column and the square of a column or the product
order       of two columns.  0 would mean that the linear effects are uncorrelated with all second-order
            effects.
two         For two columns, the share of the g x g cells, g = floor(sqrt(n)), that hold at least one run:
columns     the mean and the minimum over all pairs of columns.

The distance and L1 columns are exact; the others are computed in floating point and printed rounded.  The
random Latin hypercubes are drawn with Python's random.Random(1000 n + k).random(), which gives the same
numbers on every machine.  Needs numpy.  About one minute.
"""
import math, os, random, re, sys
import numpy as np
from designs import HERE, all_designs

def draws(n):
    return 1000 if n <= 64 else 200 if n <= 128 else 50 if n <= 256 else 20

OUT = os.path.join(HERE, 'METRICS.md')
COLUMNS = ['design', 'runs', 'columns', 'distance', 'L1', 'MaxPro', 'ratio', 'second order',
           'two columns, mean', 'two columns, minimum']


def distances_and_maxpro(X):
    """(smallest squared distance, smallest L1 distance in level steps, log of the MaxPro criterion)."""
    n, k = X.shape
    U = X.astype(np.float64) / (2 * n)                 # cell centres of the unit cube, up to a shift
    d2min, l1min, logs = None, None, []
    for i in range(n - 1):
        D = X[i + 1:] - X[i]                            # integer differences, never 0 in a Latin hypercube
        d2, l1 = int((D * D).sum(axis=1).min()), int(np.abs(D).sum(axis=1).min())
        d2min = d2 if d2min is None else min(d2min, d2)
        l1min = l1 if l1min is None else min(l1min, l1)
        logs.append(-2 * np.log(np.abs(U[i + 1:] - U[i])).sum(axis=1))
    logs = np.concatenate(logs)                         # log of 1 / product of squared differences
    m = logs.max()
    log_mean = m + math.log(np.exp(logs - m).mean())
    return d2min, l1min // 2, log_mean / k


def random_maxpro(n, k):
    """Median of the log MaxPro criterion of draws(n) random Latin hypercubes with n runs and k columns."""
    rng = random.Random(1000 * n + k)
    levels = list(range(-(n - 1), n, 2))
    out = []
    for _ in range(draws(n)):
        cols = []
        for _ in range(k):
            c = levels[:]
            for i in range(n - 1, 0, -1):               # Fisher-Yates with random(), the same on every machine
                j = int(rng.random() * (i + 1))
                c[i], c[j] = c[j], c[i]
            cols.append(c)
        out.append(distances_and_maxpro(np.array(cols, dtype=np.int64).T)[2])
    return float(np.median(out))


def second_order(X):
    """Largest |correlation| between a column and a square or a product of two columns."""
    n, k = X.shape
    S = n * (n * n - 1) / 3
    Xf, best = X.astype(np.float64), 0.0
    for j in range(k):
        P = Xf[:, j:j + 1] * Xf[:, j:]                  # the products of column j with the columns j, j + 1, ...
        v = n * (P * P).sum(axis=0) - P.sum(axis=0) ** 2
        M = np.abs(Xf.T @ P).max(axis=0)                # columns sum to zero, so this is the covariance times n
        ok = v > 0
        if ok.any():
            best = max(best, float(np.sqrt(n * M[ok] ** 2 / (S * v[ok])).max()))
    return best


def two_columns(X):
    """(mean, minimum) over the pairs of columns of the share of the g x g cells that hold a run."""
    n, k = X.shape
    g = math.isqrt(n)
    cell = (((X + (n - 1)) // 2) * g) // n              # the rank 0, ..., n - 1 of a level, cut into g groups
    total, count, lowest = 0, 0, g * g
    for a in range(k - 1):
        code = np.sort(cell[:, a:a + 1] * g + cell[:, a + 1:], axis=0)
        used = (np.diff(code, axis=0) != 0).sum(axis=0) + 1
        total, count, lowest = total + int(used.sum()), count + used.size, min(lowest, int(used.min()))
    return total / count / (g * g), lowest / (g * g)


def measures(name, rows):
    X = np.array(rows, dtype=np.int64)
    n, k = X.shape
    S = n * (n * n - 1) // 3
    d2, l1, logmp = distances_and_maxpro(X)
    cover_mean, cover_min = two_columns(X)
    return [name, n, k, d2 * n / (2 * k * S), 3 * l1 / (k * (n + 1)), math.exp(logmp),
            math.exp(logmp - random_maxpro(n, k)), second_order(X), cover_mean, cover_min]


def fmt(row):
    name, n, k, dist, l1, mp, ratio, so, cm, cl = row
    return [name, str(n), str(k), '%.4f' % dist, '%.3f' % l1, '%.4g' % mp, '%.2f' % ratio, '%.3f' % so,
            '%.2f' % cm, '%.2f' % cl]


def table(rows):
    lines = ['| ' + ' | '.join(COLUMNS) + ' |', '|' + '---|' * len(COLUMNS)]
    lines += ['| ' + ' | '.join(r) + ' |' for r in rows]
    return '\n'.join(lines)


HEAD = """# Measures of the designs

Written by `metrics.py`; `python3 metrics.py --check` computes the table again and compares. Every design is
an orthogonal Latin hypercube, so its columns are uncorrelated; the table says how well its runs fill the
space. A name `designs_fc.json n,k` is the design with n runs and k columns of that file.

| Column | Meaning | Good values |
|---|---|---|
| distance | smallest squared Euclidean distance between two runs, divided by the bound 2kS/n of Theorem 5 of the paper | 1 is the most an orthogonal Latin hypercube can have |
| L1 | smallest L1 distance between two runs, divided by the average L1 distance k(n + 1)/3 of a Latin hypercube | at most 1; larger is better |
| MaxPro | maximum projection criterion of Joseph, Gul and Ba (2015), design scaled to the unit cube | smaller is better |
| ratio | MaxPro divided by its median for random Latin hypercubes of the same size (1000 of them up to 64 runs, fewer above); it moves by about 1% with other draws | below 1 is better than random |
| second order | largest absolute correlation between a column and a square or a product of two columns | smaller is better |
| two columns | share of the g × g cells, g = ⌊√n⌋, that hold a run, for two columns: mean and minimum over all pairs of columns | larger is better; 1 means that every cell holds a run |

The distance and L1 columns are exact. The others are computed in floating point and rounded.

"""


def main():
    args = sys.argv[1:]
    check = '--check' in args
    pick = [a for a in args if not a.startswith('--')]
    designs = sorted(all_designs(), key=lambda t: (len(t[1]), len(t[1][0]), t[0]))
    if pick:
        designs = [d for d in designs if any(p in d[0] for p in pick)]
    rows = []
    for name, D in designs:
        rows.append(fmt(measures(name, D)))
        print('  '.join(rows[-1]), flush=True)
    if pick:
        return
    best = [r[0] for r in rows if r[3] == '1.0000' and float(r[6]) < 1]
    text = (HEAD + table(rows) + '\n\nThe %d designs that attain the bound of Theorem 5 (distance 1) and are better than random '
            'Latin hypercubes on MaxPro (ratio below 1): %s.\n' % (len(best), ', '.join('`%s`' % b for b in best)))
    if check:
        old = open(OUT).read()
        cells = lambda s: [[c.strip() for c in l.strip('|\n').split('|')] for l in s.splitlines()
                           if re.match(r'\| (olh|designs_fc)', l)]
        a, b = cells(old), cells(text)
        bad = [x[0] for x, y in zip(a, b) if x != y] + (['number of designs'] if len(a) != len(b) else [])
        print('METRICS.md agrees with this run: %d designs' % len(b) if not bad else 'DIFFERENT: %s' % bad)
        sys.exit(1 if bad else 0)
    open(OUT, 'w').write(text)
    print('wrote', OUT)


if __name__ == '__main__':
    main()
