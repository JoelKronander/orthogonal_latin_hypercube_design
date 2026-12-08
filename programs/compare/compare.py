"""Our designs against Latin hypercubes that are optimised for space filling, and against a published
orthogonal Latin hypercube.

    python3 compare.py            # computes the measures and writes ../../designs/COMPARISON.md
    python3 compare.py --check    # computes them again and compares with that file
    python3 compare.py --make     # runs the optimisations again and rewrites the design files of this folder

The measures are those of ../../designs/metrics.py, and one more: the largest absolute correlation between
two columns, which is 0 for an orthogonal design.

The designs that ours are compared with, for the same numbers of runs and columns:

maxpro    A Latin hypercube optimised for the MaxPro criterion of Joseph, Gul and Ba (2015) by simulated
          annealing: a move swaps two entries of one column.  This is the kind of search that the R package
          MaxPro uses (function MaxProLHD), in our own implementation; it is not that package.
maximin   A Latin hypercube optimised for the criterion phi_p of Morris and Mitchell (1995) with Euclidean
          distances, by the same kind of simulated annealing.  Small phi_p with large p means that the
          smallest distance between two runs is large.  Four runs, with p = 15, 30, 60 and 100; the design
          with the largest smallest distance is kept.
scipy     scipy.stats.qmc.LatinHypercube(d=k, scramble=False, optimization='random-cd', seed=1): a Latin
          hypercube whose centred discrepancy is lowered by random swaps (scipy 1.18.1).
random    The median of each measure over 200 random Latin hypercubes.

These three designs are the results of searches of a fixed length, so better ones may exist.  They are
stored in this folder (maxpro_n_k.txt, maximin_n_k.txt, scipy_n_k.txt, integer scaling of the paper) and
--make writes them again.

The published orthogonal Latin hypercube is that of Sun, Liu and Lin (2009) with 2^(c+1) runs and 2^c
columns, built by their recursion (the function sun_liu_lin below).  It contains the negative of each
of its runs.  It is compared with our designs with the same number of runs, which have more columns.

Needs numpy; --make also needs scipy.  A few seconds; --make takes about ten minutes.
"""
import math, os, random, re, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DESIGNS = os.path.join(HERE, '..', '..', 'designs')
sys.path.insert(0, DESIGNS)
import metrics
from designs import design, read_txt

OUT = os.path.join(DESIGNS, 'COMPARISON.md')
SIZES = [(16, 14, ['', '_2', '_rule']), (28, 26, ['', '_2']), (40, 38, ['', '_2']), (52, 50, [''])]
MOVES = 3000000


# ---------------------------------------------------------------- the optimisations (--make)

def anneal_maxpro(n, k, rng, moves=MOVES, t0=0.03, t1=0.0003):
    """Simulated annealing on the logarithm of the sum over the pairs of runs of 1 / prod (x_il - x_jl)^2."""
    R = np.array([rng.permutation(n) for _ in range(k)]).T          # ranks 0, ..., n - 1 in every column
    L2 = np.zeros(n); L2[1:] = 2 * np.log(np.arange(1, n))

    def table(R):
        W = np.zeros((n, n))
        for l in range(k):
            W -= L2[np.abs(R[:, l][:, None] - R[:, l][None, :])]
        c = W[~np.eye(n, dtype=bool)].max()
        E = np.exp(W - c); np.fill_diagonal(E, 0.0)
        return E, c
    E, c = table(R)
    F = E.sum() / 2
    best, bestR = math.log(F) + c, R.copy()
    cool = (t1 / t0) ** (1.0 / moves)
    T, accepted = t0, 0
    cols, aa, bb, uu = rng.integers(k, size=moves), rng.integers(n, size=moves), rng.integers(n - 1, size=moves), rng.random(moves)
    for it in range(moves):
        l, a = cols[it], aa[it]
        b = bb[it] + (bb[it] >= a)
        col = R[:, l]
        g = L2[np.abs(col - col[a])] - L2[np.abs(col - col[b])]
        g[a] = g[b] = 0.0
        eg = np.exp(g)
        dF = E[a] @ (eg - 1) + E[b] @ (1 / eg - 1)
        delta = math.log1p(dF / F) if dF > -F else -math.inf
        if delta <= 0 or uu[it] < math.exp(-delta / T):
            E[a] *= eg; E[:, a] = E[a]
            E[b] /= eg; E[:, b] = E[b]
            F += dF
            R[a, l], R[b, l] = R[b, l], R[a, l]
            accepted += 1
            if accepted % 20000 == 0:                               # remove the rounding of the updates
                E, c = table(R); F = E.sum() / 2
            if math.log(F) + c < best - 1e-12:
                best, bestR = math.log(F) + c, R.copy()
        T *= cool
    return 2 * bestR - (n - 1)


def anneal_maximin(n, k, rng, p=60, moves=MOVES, t0=0.002, t1=0.00002):
    """Simulated annealing on the logarithm of phi_p^p = sum over the pairs of runs of d^(-p), d Euclidean."""
    R = np.array([rng.permutation(n) for _ in range(k)]).T.astype(np.float64)

    def table(R):
        G = R @ R.T
        D2 = np.diag(G)[:, None] + np.diag(G)[None, :] - 2 * G
        np.fill_diagonal(D2, 1.0)
        scale = D2[~np.eye(n, dtype=bool)].min()
        P = (D2 / scale) ** (-p / 2); np.fill_diagonal(P, 0.0)
        return D2, P, scale
    D2, P, scale = table(R)
    F = P.sum() / 2
    best, bestR = math.log(F) - (p / 2) * math.log(scale), R.copy()
    cool = (t1 / t0) ** (1.0 / moves)
    T, accepted = t0, 0
    cols, aa, bb, uu = rng.integers(k, size=moves), rng.integers(n, size=moves), rng.integers(n - 1, size=moves), rng.random(moves)
    for it in range(moves):
        l, a = cols[it], aa[it]
        b = bb[it] + (bb[it] >= a)
        col = R[:, l]
        h = (col[b] - col) ** 2 - (col[a] - col) ** 2
        h[a] = h[b] = 0.0
        Da, Db = D2[a] + h, D2[b] - h
        Pa, Pb = (Da / scale) ** (-p / 2), (Db / scale) ** (-p / 2)
        Pa[a] = Pb[b] = 0.0
        dF = (Pa - P[a]).sum() + (Pb - P[b]).sum()
        delta = math.log1p(dF / F) if dF > -F else -math.inf
        if delta <= 0 or uu[it] < math.exp(-delta / T):
            D2[a] = Da; D2[:, a] = Da; D2[b] = Db; D2[:, b] = Db
            P[a] = Pa; P[:, a] = Pa; P[b] = Pb; P[:, b] = Pb
            D2[a, a] = D2[b, b] = 1.0
            F += dF
            R[a, l], R[b, l] = R[b, l], R[a, l]
            accepted += 1
            if accepted % 20000 == 0:
                D2, P, scale = table(R); F = P.sum() / 2
            value = math.log(F) - (p / 2) * math.log(scale)
            if value < best - 1e-12:
                best, bestR = value, R.copy()
        T *= cool
    return (2 * bestR - (n - 1)).astype(np.int64)


def scipy_cd(n, k):
    from scipy.stats import qmc
    U = qmc.LatinHypercube(d=k, scramble=False, optimization='random-cd', seed=1).random(n)
    R = np.floor(U * n).astype(np.int64)
    return 2 * R - (n - 1)


def make():
    for n, k, _ in SIZES:
        def maximin():
            runs = [anneal_maximin(n, k, np.random.default_rng(n), p=p, t0=t0, t1=t0 / 100)
                    for p, t0 in ((15, 0.02), (30, 0.005), (60, 0.002), (100, 0.001))]
            return max(runs, key=lambda X: metrics.distances_and_maxpro(X)[0])
        for kind, f in (('maxpro', lambda: anneal_maxpro(n, k, np.random.default_rng(n))),
                        ('maximin', maximin),
                        ('scipy', lambda: scipy_cd(n, k))):
            X = f()
            assert all(sorted(X[:, j].tolist()) == list(range(-(n - 1), n, 2)) for j in range(k))
            path = os.path.join(HERE, '%s_%d_%d.txt' % (kind, n, k))
            open(path, 'w').write('\n'.join(' '.join(str(v) for v in r) for r in X.tolist()) + '\n')
            print('wrote', os.path.basename(path), flush=True)


# ---------------------------------------------------------------- the published design

def sun_liu_lin(c):
    """Sun, Liu and Lin (2009): an orthogonal Latin hypercube with 2^(c+1) runs and 2^c columns."""
    S, T, u = np.array([[1, 1], [1, -1]]), np.array([[1, 2], [2, 1]]), 2
    star = lambda A: np.vstack([-A[:len(A) // 2], A[len(A) // 2:]])
    for _ in range(c - 1):
        S, T, u = np.block([[S, -star(S)], [S, star(S)]]), np.block([[T, T + u], [T + u, T]]), 2 * u
    L = S * (2 * T - 1)
    X = np.vstack([L, -L])
    n = 2 * u
    assert all(sorted(X[:, j].tolist()) == list(range(-(n - 1), n, 2)) for j in range(u))
    assert not (X.T @ X - np.diag(np.diag(X.T @ X))).any()
    return X


# ---------------------------------------------------------------- the measures

def max_correlation(X):
    n, k = X.shape
    S = n * (n * n - 1) / 3
    G = np.abs(X.T @ X).astype(np.float64); np.fill_diagonal(G, 0.0)
    return float(G.max() / S)


def row(label, X, base):
    X = np.array(X, dtype=np.int64)
    n, k = X.shape
    S = n * (n * n - 1) // 3
    d2, l1, logmp = metrics.distances_and_maxpro(X)
    cm, cl = metrics.two_columns(X)
    return [label, n, k, d2 * n / (2 * k * S), 3 * l1 / (k * (n + 1)), math.exp(logmp), math.exp(logmp - base),
            max_correlation(X), metrics.second_order(X), cm, cl]


def random_row(n, k, base, draws=200):
    rng = random.Random(7000 * n + k)
    levels = list(range(-(n - 1), n, 2))
    rows = []
    for _ in range(draws):
        cols = []
        for _ in range(k):
            c = levels[:]
            for i in range(n - 1, 0, -1):
                j = int(rng.random() * (i + 1)); c[i], c[j] = c[j], c[i]
            cols.append(c)
        rows.append(row('', np.array(cols).T, base)[3:])
    med = np.median(np.array(rows), axis=0).tolist()
    return ['random Latin hypercube (median of %d)' % draws, n, k] + med


COLUMNS = ['design', 'runs', 'columns', 'distance', 'L1', 'MaxPro', 'ratio', 'correlation', 'second order',
           'two columns, mean', 'two columns, minimum']


def fmt(r):
    return [r[0], str(r[1]), str(r[2]), '%.4f' % r[3], '%.3f' % r[4], '%.4g' % r[5], '%.2f' % r[6],
            '%.3f' % r[7], '%.3f' % r[8], '%.2f' % r[9], '%.2f' % r[10]]


def table(rows):
    lines = ['| ' + ' | '.join(COLUMNS) + ' |', '|' + '---|' * len(COLUMNS)]
    return '\n'.join(lines + ['| ' + ' | '.join(fmt(r)) + ' |' for r in rows])


HEAD = """# Our designs against other Latin hypercubes

Written by `../programs/compare/compare.py`; `--check` computes the tables again and compares. The columns
are those of [`METRICS.md`](METRICS.md), and "correlation" is the largest absolute correlation between two
columns, which is 0 for an orthogonal design.

## Against Latin hypercubes optimised for space filling, same runs and columns

`ours` are the designs of this folder. `maxpro` is a Latin hypercube optimised for the MaxPro criterion of
Joseph, Gul and Ba (2015) by simulated annealing, and `maximin` one optimised for the criterion φ_p of Morris
and Mitchell (1995), the best of four runs with p = 15, 30, 60 and 100. Both are our own implementations,
with 3 million moves a run, so better designs may exist, and neither is the output of the R package MaxPro.
On three cases small enough to list all Latin hypercubes (6 × 2, 5 × 3, 7 × 2) the MaxPro search finds the
optimum. `scipy` is the Latin hypercube of
`scipy.stats.qmc.LatinHypercube` with `optimization='random-cd'`. The files of these designs are in
`../programs/compare`.

"""

MID = """

## Against the orthogonal Latin hypercube of Sun, Liu and Lin (2009), same runs

Their design has 2^(c+1) runs and 2^c columns and contains the negative of each of its runs, so no column
is correlated with a second-order term. It is built here by their recursion (`sun_liu_lin` in
`programs/compare/compare.py`). Ours have n − 2 or n − 4 columns.

"""


def main():
    if '--make' in sys.argv:
        make()
    rows1 = []
    for n, k, tags in SIZES:
        base = metrics.random_maxpro(n, k)
        for t in tags:
            rows1.append(row('ours: `olh%d_%d%s`' % (n, k, t), design(n, k, t), base))
        for kind in ('maxpro', 'maximin', 'scipy'):
            rows1.append(row(kind, read_txt(os.path.join(HERE, '%s_%d_%d.txt' % (kind, n, k))), base))
        rows1.append(random_row(n, k, base))
    rows2 = []
    for c, (n, k, tag) in zip(range(3, 9), [(16, 14, '_rule'), (32, 28, '_rule'), (64, 60, '_rule'),
                                            (128, 124, '_rule'), (256, 254, '_rule'), (512, 508, '_rule')]):
        X = sun_liu_lin(c)
        rows2.append(row('Sun, Liu and Lin (2009)', X, metrics.random_maxpro(n, n // 2)))
        rows2.append(row('ours: `olh%d_%d%s`' % (n, k, tag), design(n, k, tag), metrics.random_maxpro(n, k)))
    text = HEAD + table(rows1) + MID + table(rows2) + '\n'
    if '--check' in sys.argv:
        cells = lambda s: [l for l in s.splitlines() if l.startswith('| ') and not l.startswith('| design')]
        same = cells(open(OUT).read()) == cells(text)
        print('COMPARISON.md agrees with this run' if same else 'DIFFERENT')
        sys.exit(0 if same else 1)
    open(OUT, 'w').write(text)
    print(text)


if __name__ == '__main__':
    main()
