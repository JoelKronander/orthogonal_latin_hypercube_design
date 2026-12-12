#!/usr/bin/env python3
"""The steps of the printed proof of Theorem 1 (Section 3 of the paper), checked on examples.

The Lean proof of Theorem 1 takes another route than the printed one (Appendix B of the paper), so the
steps below are not formalised.  This program checks them with exact rational arithmetic on the designs
of ../../designs and on ranges of numbers.  It is a check on examples, not a proof.

1. Completion lemma, 4 divides n.  The quaternion vectors f_1, ..., f_n are turned onto the columns by
   reflections.  Checked: the n vectors are mutually orthogonal with squared length S, the first k are
   the columns, and the means b_j of the others satisfy b_1^2 + ... + b_(n-k)^2 = A = (n^2 - 1)/3.
2. Completion lemma, odd n.  The basis is f_1, ..., f_(n-r) and r coordinate vectors, with
   r = n mod 4.  Checked: after the reflections the basis is orthogonal with squared lengths S and 1, the
   all-ones vector is a combination of the vectors that have not become columns, and
   n = (sum of the squared coefficients, each times the squared length of its vector).
3. The parity test.  For odd primes p < 40, every non-square u modulo p and all integers 0 <= x, y < p^2,
   not both zero: the power of p in x^2 - u y^2 is even.  (Rational x and y reduce to integers by a common
   denominator, which changes the power by an even number.)
4. The three vectors of a plane.  For every odd prime p < 60 and every (a, b, c) modulo p that is not
   (0, 0, 0): p does not divide all three of a^2 + b^2, b^2 + c^2, c^2 + a^2.
5. The consequences of the table.  For n = 1 (mod 4), n < 200000: M/2 = 3 (mod 4) exactly in the classes
   13, 17, 21 (mod 24), where M = (n + 1)/gcd(n + 1, 3).  For odd n < 200000, every n = 5 (mod 8) is 13 or
   21 modulo 24 or has a prime p = 2 (mod 3) to an odd power, and every n = 19 (mod 24) has a prime
   p = 5 or 7 (mod 12) to an odd power.
6. Theorem 3 (b), the printed step: for 3 <= m <= 60 not a power of 2, m = 2^s t with t odd and
   D = 2^t - 1: D = 3 (mod 4), D is prime to 3, and (4^m - 1)/D = 2^(s+1) modulo D is prime to D.

    python3 printed_proof_check.py            (about 15 seconds)
"""
import math, os, sys
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs'))
from designs import design


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def four_squares(S):
    r = math.isqrt(S)
    for a in range(r, -1, -1):
        for b in range(min(a, math.isqrt(S - a * a)), -1, -1):
            rest = S - a * a - b * b
            for c in range(min(b, math.isqrt(rest)), -1, -1):
                d2 = rest - c * c
                d = math.isqrt(d2)
                if d * d == d2:
                    return a, b, c, d
    raise ValueError(S)


def reflect(vectors, u, v):
    """The reflection that takes u to v, applied to every vector (the identity when u = v)."""
    if u == v:
        return vectors
    d = [a - b for a, b in zip(u, v)]
    dd = dot(d, d)
    return [[yi - 2 * dot(y, d) / dd * di for yi, di in zip(y, d)] for y in vectors]


def turned_basis(n, columns):
    """f_1, ..., f_(n-r) and r coordinate vectors, turned so that the first vectors are the columns."""
    S = n * (n * n - 1) // 3
    r = n % 4
    al, be, ga, de = four_squares(S)
    quat = [(al, be, ga, de), (-be, al, de, -ga), (-ga, -de, al, be), (-de, ga, -be, al)]
    basis = []
    for block in range((n - r) // 4):
        for q in quat:
            v = [F(0)] * n
            v[4 * block:4 * block + 4] = [F(x) for x in q]
            basis.append(v)
    for j in range(n - r, n):
        v = [F(0)] * n
        v[j] = F(1)
        basis.append(v)
    m = min(len(columns), n - r)
    for i in range(m):
        basis = reflect(basis, basis[i], columns[i])
    assert all(basis[i] == columns[i] for i in range(m))
    lengths = [dot(b, b) for b in basis]
    assert lengths == [F(S)] * (n - r) + [F(1)] * r
    assert all(dot(basis[i], basis[j]) == 0 for i in range(n) for j in range(i))
    return basis, lengths, m


def check_design(n, k, tag=''):
    rows = design(n, k, tag)
    columns = [[F(x) for x in col] for col in zip(*rows)]
    S = n * (n * n - 1) // 3
    A = F(n * n - 1, 3)
    basis, lengths, m = turned_basis(n, columns)
    ones = [F(1)] * n
    coef = [dot(ones, b) / l for b, l in zip(basis, lengths)]
    assert all(c == 0 for c in coef[:m])
    assert sum(c * c * l for c, l in zip(coef, lengths)) == n
    if n % 4 == 0:
        means = [sum(b) / n for b in basis[k:]]
        assert sum(b * b for b in means) == A
        assert [sum(b * y[i] for b, y in zip(means, basis[k:])) / A for i in range(n)] == ones
        return 'completion lemma: b_1^2 + ... + b_%d^2 = %s' % (n - k, A)
    left = [str(l) for l in lengths[m:]]
    return 'n = sum over %d vectors of squared length S and %d of squared length 1' % (left.count(str(S)), left.count('1'))


def power(p, t):
    v = 0
    while t % p == 0:
        t //= p
        v += 1
    return v


def primes_below(N):
    sieve = bytearray([1]) * N
    sieve[:2] = b'\0\0'
    for i in range(2, math.isqrt(N) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(N) if sieve[i]]


def odd_power_primes(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            v = 0
            while n % p == 0:
                n //= p
                v += 1
            if v % 2:
                out.append(p)
        p += 1
    if n > 1:
        out.append(n)
    return out


def main():
    print('1, 2. Completion lemma, on designs')
    for n, k, tag in [(4, 2, ''), (8, 4, ''), (12, 8, ''), (16, 14, ''), (20, 12, ''), (28, 26, ''),
                      (5, 2, ''), (7, 3, ''), (9, 5, ''), (11, 8, ''), (13, 9, ''), (15, 10, ''), (17, 12, ''),
                      (19, 14, ''), (21, 12, ''), (23, 18, ''), (29, 26, '')]:
        print('   OLH(%d, %d): %s' % (n, k, check_design(n, k, tag)))

    print('3. Parity test')
    count = 0
    for p in [q for q in primes_below(40) if q > 2]:
        squares = {x * x % p for x in range(p)}
        for u in range(1, p):
            if u in squares:
                continue
            for x in range(p * p):
                for y in range(p * p):
                    if x or y:
                        t = x * x - u * y * y
                        assert t != 0 and power(p, t) % 2 == 0, (p, u, x, y)
                        count += 1
    print('   %d cases, the power of p is even in all' % count)

    print('4. The three vectors of a plane')
    ps = [p for p in primes_below(60) if p > 2]
    for p in ps:
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    if (a, b, c) != (0, 0, 0):
                        assert (a * a + b * b) % p or (b * b + c * c) % p or (c * c + a * a) % p, (p, a, b, c)
    print('   holds for the %d odd primes below 60' % len(ps))

    print('5. The consequences of the table')
    for n in range(5, 200000, 4):
        M = (n + 1) // math.gcd(n + 1, 3)
        assert M % 2 == 0 and ((M // 2) % 4 == 3) == (n % 24 in (13, 17, 21)), n
    print('   M/2 = 3 (mod 4) exactly in the classes 13, 17, 21 (mod 24), for n = 1 (mod 4) below 200000')
    c5 = c19 = 0
    for n in range(3, 200000, 2):
        if n % 8 == 5:
            c5 += 1
            assert n % 24 in (13, 21) or any(p % 3 == 2 for p in odd_power_primes(n)), n
        if n % 24 == 19:
            c19 += 1
            assert any(p % 12 in (5, 7) for p in odd_power_primes(n)), n
    print('   %d run sizes 5 (mod 8) and %d run sizes 19 (mod 24) below 200000, all covered' % (c5, c19))

    print('6. Theorem 3 (b)')
    ms = []
    for m in range(3, 61):
        if m & (m - 1) == 0:
            continue
        s, t = 0, m
        while t % 2 == 0:
            t //= 2
            s += 1
        D = 2 ** t - 1
        assert t >= 3 and D % 4 == 3 and D % 3 == 1
        Q, rem = divmod(4 ** m - 1, D)
        assert rem == 0 and Q % D == 2 ** (s + 1) % D and math.gcd(Q, D) == 1
        ms.append(m)
    print('   holds for the %d values of m from 3 to 60 that are not powers of 2' % len(ms))
    print('All checks passed.')


if __name__ == '__main__':
    main()
