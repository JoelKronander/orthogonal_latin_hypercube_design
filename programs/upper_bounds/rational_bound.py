#!/usr/bin/env python3
"""The bound that rational quadratic forms give for the number of columns, against the rules proved in Lean.

For n runs let S = n(n^2 - 1)/3.  In the integer scaling of the paper the k columns of an orthogonal Latin
hypercube are mutually orthogonal vectors of squared length S in Q^n, and each is orthogonal to the
all-ones vector.  The completion lemma of the paper uses nothing else of a design.  So the best bound that
this method can give is

    r(n) = the largest k for which Q^n has k mutually orthogonal vectors of squared length S,
           all orthogonal to the all-ones vector.

Such vectors exist exactly when the form <n> + k<S> + U is equivalent over Q to the sum of n squares, for
a positive definite form U of dimension c = n - 1 - k (Witt's theorem).  By the Hasse-Minkowski theorem
this is a question about the determinant and the Hasse invariants of U (Serre, A Course in Arithmetic,
Chapter IV, Proposition 6, Proposition 7 and Theorem 9):

    U has determinant d = n S^k up to squares, and at every prime p the Hasse invariant
    e_p = (n, S)_p^k (S, S)_p^(k(k-1)/2) (d, -1)_p     (Hilbert symbols);
    c = 0: d must be a square, and e_p = 1 for all p;
    c = 1: e_p = 1 for all p;
    c = 2: e_p = 1 at every p for which -d is a square in Q_p;
    c >= 3: U always exists.

So r(n) is n - 1, n - 2, n - 3 or n - 4.

The program computes r(n) for 3 <= n <= N (default 5000) with n not 2 modulo 4, and compares it with the
bound that the theorems of ../../lean give.  The rules are written here as the Lean theorems state them:
`theorem1`, `theorem1_four_dvd` and `theorem1_odd` (lean/Theorem1.lean),
`prime_divisor_bound` (lean/Remarks.lean), and `colsLe_one_mod_four_three`, `colsLe_three_mod_four_three`,
`colsLe_one_mod_four_three_even` and `colsLe_three_mod_four_sub_prime` (lean/TighterBounds.lean).

What this is not.  It is a computation for the run sizes up to N, not a proof for all run sizes.  Two
bounds in Lean are left out of the comparison because they use that the entries are integers: an odd square
that is divisible by 3 has no n - 1 columns (part of `theorem1_odd`), and `colsLe_three_adic_integral`.  The
program lists the run sizes where these two go below r(n).

usage: python3 rational_bound.py [N]        about a second for N = 5000; exit status 1 if a rule set
                                            and r(n) differ, or if a self-test fails
"""
import math
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 5000


def factor(m):
    f, d = {}, 2
    while d * d <= m:
        while m % d == 0:
            f[d] = f.get(d, 0) + 1
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f


FAC = {m: factor(m) for m in range(1, N + 2)}


def val(x, p):
    """x = p^v * u with u prime to p: returns (v, u)."""
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v, x


def hilbert(a, b, p):
    """The Hilbert symbol (a, b)_p for nonzero integers a, b and a prime p (Serre, Chapter III, Theorem 1)."""
    al, u = val(a, p)
    be, v = val(b, p)
    if p == 2:
        eps = lambda x: ((x - 1) // 2) % 2
        om = lambda x: ((x * x - 1) // 8) % 2
        return -1 if (eps(u) * eps(v) + al * om(v) + be * om(u)) % 2 else 1
    leg = lambda x: 1 if pow(x % p, (p - 1) // 2, p) == 1 else -1
    r = -1 if (al * be * ((p - 1) // 2)) % 2 else 1
    if be % 2:
        r *= leg(u)
    if al % 2:
        r *= leg(v)
    return r


def is_square_in_Qp(x, p):
    v, u = val(x, p)
    if v % 2:
        return False
    return u % 8 == 1 if p == 2 else pow(u % p, (p - 1) // 2, p) == 1


def S_of(n):
    return n * (n * n - 1) // 3


def rational_bound(n):
    """r(n), see the text at the top."""
    S = S_of(n)
    primes = {2, 3} | set(FAC[n]) | set(FAC[n - 1]) | set(FAC[n + 1])      # elsewhere every symbol is 1
    for c in range(4):
        k = n - 1 - c
        d = n * (S if k % 2 else 1)
        ok = not (c == 0 and math.isqrt(d) ** 2 != d)
        for p in primes:
            if not ok:
                break
            e = hilbert(d, -1, p)
            if k % 2:
                e *= hilbert(n, S, p)
            if (k * (k - 1) // 2) % 2:
                e *= hilbert(S, S, p)
            if c <= 1 and e != 1:
                ok = False
            if c == 2 and e != 1 and is_square_in_Qp(-d, p):
                ok = False
        if ok:
            return k
    raise AssertionError('a form of dimension 3 always exists')


def sum_of_two_squares(m):
    return all(not (p % 4 == 3 and e % 2) for p, e in factor(m).items())


def odd_power_in_S(n, q):
    return val(S_of(n), q)[0] % 2 == 1


def is_square(n):
    return math.isqrt(n) ** 2 == n


# The rules, each as its Lean theorem states it: (name, the columns it leaves, condition on n).
RATIONAL_RULES = [
    ('theorem1_four_dvd', 2,
     lambda n: n % 4 == 0),
    ('theorem1, n = 0 (mod 4) and n - 2 columns', 3,
     lambda n: n % 4 == 0 and not sum_of_two_squares(3 * (n * n - 1))),
    ('theorem1_odd, n - 1 columns: n is not a square', 2,
     lambda n: n % 2 == 1 and not is_square(n)),
    ('theorem1_odd, the classes 5 (mod 8) and 19 (mod 24)', 3,
     lambda n: n % 8 == 5 or n % 24 == 19),
    ('theorem1_odd, a prime divides n to an odd power', 3,
     lambda n: n % 2 == 1 and any(e % 2 and ((n % 4 == 1 and p % 3 == 2) or (n % 4 == 3 and p % 12 in (5, 7)))
                                   for p, e in FAC[n].items())),
    ('theorem1_odd, the classes 7 (mod 8) and 13, 17, 21 (mod 24)', 4,
     lambda n: n % 8 == 7 or n % 24 in (13, 17, 21)),
    ('prime_divisor_bound', 4,
     lambda n: n % 4 == 1 and n >= 5 and any(q % 4 == 3 and odd_power_in_S(n, q) for q in FAC[n + 1])),
    ('colsLe_one_mod_four_three, colsLe_three_mod_four_three', 3,
     lambda n: n % 2 == 1 and n >= 5 and val(n, 3)[0] % 2 == 1 and val(n, 3)[1] % 3 == 2),
    ('colsLe_one_mod_four_three_even', 4,
     lambda n: n % 4 == 1 and n >= 5 and val(n, 3)[0] >= 2 and val(n, 3)[0] % 2 == 0 and val(n, 3)[1] % 3 == 2),
    ('colsLe_three_mod_four_sub_prime', 3,
     lambda n: n % 4 == 3 and any(q % 4 == 3 and odd_power_in_S(n, q) for q in FAC[n - 1])),
]
INTEGRAL_RULES = [
    ('theorem1_odd, n - 1 columns: an odd square divisible by 3', 2,
     lambda n: n % 2 == 1 and is_square(n) and n % 3 == 0),
    ('colsLe_three_adic_integral', 3,
     lambda n: n % 2 == 1 and val(n, 3)[0] >= 2 and val(n, 3)[0] % 2 == 0),
]


def bound_from(rules, n, leave_out=None):
    drop = 1                                                              # cols_le_pred: at most n - 1 columns
    for name, d, cond in rules:
        if name != leave_out and cond(n):
            drop = max(drop, d)
    return n - drop


def self_test():
    """The Hilbert symbol: the product formula over all places, symmetry, (a, -a) = 1 and (a, 1 - a) = 1."""
    rng = [x for x in range(-60, 61) if x != 0]
    for a in rng:
        for b in rng:
            ps = set(factor(abs(a))) | set(factor(abs(b))) | {2}
            prod = -1 if (a < 0 and b < 0) else 1
            for p in ps:
                h = hilbert(a, b, p)
                prod *= h
                assert h == hilbert(b, a, p), (a, b, p)
            assert prod == 1, (a, b)
        for p in set(factor(abs(a))) | {2, 3, 5, 7}:
            assert hilbert(a, -a, p) == 1, (a, p)
            if a != 1:
                assert hilbert(a, 1 - a, p) == 1, (a, p)
    # r(n) is an upper bound for k*(n), so it is at least every known value of k*(n).
    known = {4: 2, 5: 2, 7: 3, 8: 4, 9: 5, 11: 8, 12: 8, 16: 14, 28: 26, 29: 26, 33: 30, 40: 38, 52: 50, 53: 50,
             256: 254}
    for n, k in known.items():
        if n <= N:
            assert rational_bound(n) >= k, (n, k)
    for n, r in {4: 2, 5: 2, 7: 3, 8: 5, 9: 8, 13: 9, 16: 14, 25: 24, 29: 26, 33: 30, 53: 50, 153: 149}.items():
        if n <= N:
            assert rational_bound(n) == r, (n, r)


def main():
    self_test()
    ns = [n for n in range(3, N + 1) if n % 4 != 2]
    r = {n: rational_bound(n) for n in ns}
    lean = {n: bound_from(RATIONAL_RULES, n) for n in ns}
    print(f'{len(ns)} run sizes: 3 <= n <= {N}, n not 2 modulo 4')
    print('the rational bound r(n) is n - 1, n - 2, n - 3, n - 4 at',
          ', '.join(str(sum(1 for n in ns if n - r[n] == d)) for d in (1, 2, 3, 4)), 'run sizes')
    below = [n for n in ns if lean[n] < r[n]]
    above = [n for n in ns if lean[n] > r[n]]
    print(f'the rules below r(n): {len(below)} {below[:10]}')
    print(f'the rules above r(n): {len(above)} {above[:10]}')
    print()
    print('run sizes where the bound is lost when one rule is left out (number, the first):')
    for name, _, _ in RATIONAL_RULES:
        lost = [n for n in ns if bound_from(RATIONAL_RULES, n, leave_out=name) > r[n]]
        print(f'  {len(lost):5d}  {name}  {lost[:6]}')
    paper = [x for x in RATIONAL_RULES if not x[0].startswith('colsLe')]
    lost = [n for n in ns if bound_from(paper, n) > r[n]]
    print(f'without lean/TighterBounds.lean (Theorem 1 and prime_divisor_bound only): {len(lost)} run sizes, '
          f'each by {sorted(set(bound_from(paper, n) - r[n] for n in lost))} column(s); the first: {lost[:8]}')
    print()
    both = RATIONAL_RULES + INTEGRAL_RULES
    lower = [n for n in ns if bound_from(both, n) < r[n]]
    print(f'the two bounds that use integer entries go below r(n) at {len(lower)} run sizes; the first: {lower[:10]}')
    ok = not below and not above
    print()
    print(f'RESULT: the rules give exactly the rational bound at every run size up to {N}' if ok else 'RESULT: DIFFERENT')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
