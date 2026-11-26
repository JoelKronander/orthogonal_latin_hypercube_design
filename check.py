"""Independent exact check of an orthogonal Latin hypercube given as rows of integers."""
import sys, itertools
def check(rows):
    n, k = len(rows), len(rows[0])
    cols = [[rows[r][c] for r in range(n)] for c in range(k)]
    levels = sorted(range(-(n - 1) // 2, (n - 1) // 2 + 1)) if n % 2 else list(range(-(n - 1), n, 2))
    perm_ok = all(sorted(col) == levels for col in cols)
    dots = {(i, j): sum(x * y for x, y in zip(cols[i], cols[j])) for i, j in itertools.combinations(range(k), 2)}
    return n, k, perm_ok, all(v == 0 for v in dots.values()), max(abs(v) for v in dots.values())
if __name__ == "__main__":
    rows = [list(map(int, line.split())) for line in open(sys.argv[1]) if line.strip() and line.strip()[0] in "-0123456789"]
    n, k, p, o, m = check(rows)
    print(f"{sys.argv[1]}: {n} runs, {k} columns; every column a permutation of the levels: {p}; all {k*(k-1)//2} column pairs orthogonal: {o} (largest |inner product| {m})")
