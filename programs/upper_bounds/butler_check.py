"""Column correlations of the Latin hypercubes of Butler (2001), in the form given by
Wang, Xiao and Mandal (arXiv:2010.09154, Section 4.2).

For an odd prime n and j = 1, ..., (n - 1)/2 the design has the columns W((i g_j + b) mod n),
i = 1, ..., n, with g_j = j, b = (n - 1)/4 for n = 1 (mod 4) and b = (3n - 1)/4 for n = 3 (mod 4),
and the Williams transformation W(x) = 2x for x <= (n - 1)/2 and W(x) = 2(n - x) - 1 otherwise.
These designs are orthogonal for a trigonometric regression model.  The program prints, for every
prime n from 5 to 61, how many pairs of columns are correlated and the largest correlation.

Expected: no correlated pair for n = 5; correlated pairs for every prime from 7 to 61, with the
largest correlation between 0.07 and 0.12.  So these are not orthogonal Latin hypercubes in the
sense of the paper, and they do not contradict Corollary 2.

Usage: python3 butler_check.py
"""
from fractions import Fraction


def williams(x, n):
    return 2 * x if x <= (n - 1) // 2 else 2 * (n - x) - 1


def design(n):
    b = (n - 1) // 4 if n % 4 == 1 else (3 * n - 1) // 4
    cols = []
    for g in range(1, (n - 1) // 2 + 1):
        col = [2 * williams((i * g + b) % n, n) - (n - 1) for i in range(1, n + 1)]
        assert sorted(col) == list(range(-(n - 1), n, 2))
        cols.append(col)
    return cols


if __name__ == "__main__":
    primes = [p for p in range(5, 62) if all(p % d for d in range(2, p))]
    for n in primes:
        cols = design(n)
        s = sum(v * v for v in cols[0])
        cors = [Fraction(sum(x * y for x, y in zip(cols[a], cols[c])), s)
                for a in range(len(cols)) for c in range(a + 1, len(cols))]
        bad = sum(1 for c in cors if c != 0)
        print(f"n = {n}: {len(cols)} columns, {bad} of {len(cors)} pairs correlated, "
              f"largest correlation {float(max(abs(c) for c in cors)):.4f}")
