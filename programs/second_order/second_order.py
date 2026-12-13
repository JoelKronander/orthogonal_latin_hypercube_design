"""Second-order correlations of the designs of Theorem 2 with n - 2 columns (Section 4.1 of the paper).

    python3 second_order.py

For three columns c_i, c_j, c_l of a design (j <= l, so squares are included) let p be the entrywise product
of c_j and c_l.  Every column sums to zero, so the correlation between c_i and p is
    m / sqrt(S (|p|^2 - (sum p)^2 / n)),    m = c_i . p,    S = n (n^2 - 1) / 3.
The script finds the largest absolute value over all i, j, l and checks, with exact integer arithmetic, that
it lies between the two bounds given below: 0.555 and 0.556 for 16 runs, 0.475 and 0.476 for 28 runs,
0.492 and 0.493 for 40 runs, 0.436 and 0.437 for 52 runs.  The paper quotes 0.56, 0.48, 0.49 and 0.44.

It also adds up m^2 over all ordered triples (i, j, l) of columns and checks that the sum is
(n - 2)(n - 4) S^3 / n, the bound of `second_order_bound` (lean/FurtherDistances.lean) for n - 2 columns, which these four designs
attain.
"""
import math, os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs'))
from designs import design

CASES = [(16, 14, 555, 556), (28, 26, 475, 476), (40, 38, 492, 493), (52, 50, 436, 437)]      # runs, columns, bounds times 1000

ok = True
for n, k, lo, hi in CASES:
    X = design(n, k); S = n * (n * n - 1) // 3
    cols = list(zip(*X))
    best = (0, 1)                                           # the largest value of n m^2 / (S v) as a fraction
    below = True; above = False
    total = 0                                               # the sum of m^2 over all ordered triples of columns
    for j in range(k):
        for l in range(j, k):
            p = [x * y for x, y in zip(cols[j], cols[l])]
            v = n * sum(x * x for x in p) - sum(p) ** 2     # n times the centred squared length of p
            if v == 0: continue                             # p is constant, so every m is 0
            for i in range(k):
                m = sum(x * y for x, y in zip(cols[i], p))
                total += (1 if j == l else 2) * m * m
                num, den = n * m * m, S * v                 # the squared correlation is num / den
                if num * best[1] > best[0] * den: best = (num, den)
                if 10 ** 6 * num > hi * hi * den: below = False
                if 10 ** 6 * num >= lo * lo * den: above = True
    good = below and above; ok = ok and good
    print(f"{'ok  ' if good else 'FAIL'} {n} runs, {k} columns: largest correlation {math.sqrt(best[0] / best[1]):.4f}, "
          f"between {lo / 1000:.3f} and {hi / 1000:.3f}")
    good = n * total == k * (2 * k - n) * S ** 3; ok = ok and good
    print(f"{'ok  ' if good else 'FAIL'} {n} runs, {k} columns: the sum of m^2 over all triples of columns is "
          f"(n - 2)(n - 4) S^3 / n = {k * (2 * k - n) * S ** 3 // n}, the second-order bound")
sys.exit(0 if ok else 1)
