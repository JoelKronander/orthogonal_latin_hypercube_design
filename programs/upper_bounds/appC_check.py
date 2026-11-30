# Checks for Appendix "Hilbert symbols in the proof of Corollary 2".
from thm2 import hilbert, is_padic_square, primes_of, bound, vp
def sqclass_eq(a, b, p=None):
    # a and b in the same rational square class?
    m = a*b
    if m <= 0: return False
    from math import isqrt
    return isqrt(m)**2 == m
bad = 0; cnt = 0
for n in range(4, 3001):
    if n % 4 == 2: continue
    N = 3*(n*n-1)
    S = 3*n*(n*n-1)            # square class of n(n^2-1)/12; note S ~ n*N
    assert sqclass_eq(S, n*N)
    ps = sorted(primes_of(6*n*(n*n-1)) | {2,3,5,7,11,13})
    for k in (n-2, n-3):
        Sk = S if k % 2 else 1
        delta = n*Sk
        for p in ps:
            Rdef = hilbert(Sk, -n, p)*hilbert(n, -1, p)*(hilbert(S, -1, p) if (k*(k-1)//2) % 2 else 1)
            if n % 4 == 1:
                Rred = hilbert(n, N, p) if k == n-2 else hilbert(N, -1, p)
                md = -n if k == n-3 else None
            elif n % 4 == 3:
                Rred = hilbert(N, -n, p)*hilbert(n, -1, p) if k == n-2 else hilbert(n, -1, p)
                md = -n if k == n-3 else None
            else:
                Rred = hilbert(N, -1, p) if k == n-2 else hilbert(N, -n, p)*hilbert(n, -1, p)
                md = -N if k == n-3 else None
            cnt += 1
            if Rdef != Rred: bad += 1
            if md is not None:
                # -delta and md in the same square class of Q_p
                if is_padic_square(-delta, p) != is_padic_square(md, p): bad += 1
print('reduction formulas: comparisons', cnt, 'mismatches', bad)
# local evaluations used in the corollary
ok = True
for n in range(5, 20000, 8):       # n = 5 mod 8: R_2 = (n,N)_2 = -1
    N = 3*(n*n-1); ok &= hilbert(n, N, 2) == -1
for n in range(7, 20000, 8):       # n = 7 mod 8: k=n-2: (N,-n)_2 (n,-1)_2 = -1 ; k=n-3: -n square in Q_2 and (n,-1)_2 = -1
    N = 3*(n*n-1)
    ok &= hilbert(N, -n, 2)*hilbert(n, -1, 2) == -1
    ok &= is_padic_square(-n, 2) and hilbert(n, -1, 2) == -1
print('2-adic evaluations for n = 5, 7 mod 8 up to 20000:', ok)
# parts 5 and 6: existence of the prime, and the two symbols
def odd_part_prime(m):
    # a prime p = 3 mod 4 dividing m to an odd power, or None
    for p in sorted(primes_of(m)):
        if p % 4 == 3 and vp(m, p)[0] % 2 == 1: return p
    return None
ok5 = ok6 = True
for n in range(13, 20000):
    N = 3*(n*n-1)
    if n % 24 in (13, 17, 21):
        m = (n+1)//2
        p = odd_part_prime(m if n % 24 != 17 else 3*m)
        ok5 &= p is not None and (n+1) % p == 0 and vp(N, p)[0] % 2 == 1
        if p: ok5 &= is_padic_square(-n, p) and hilbert(N, -1, p) == -1 and hilbert(n, N, p) == -1
        ok5 &= bound(n) <= n-4 if n < 3000 else True
    if n % 24 == 19:
        a = (n-1)//2
        p = odd_part_prime(3*a)
        ok6 &= p is not None and vp(N, p)[0] % 2 == 1 and (n*(n+1)) % p != 0
        if p: ok6 &= hilbert(N, -n, p)*hilbert(n, -1, p) == -1
        ok6 &= bound(n) <= n-3 if n < 3000 else True
print('part 5 (n = 13, 17, 21 mod 24) up to 20000:', ok5, '| part 6 (n = 19 mod 24):', ok6)
# multiples of 4, k = n-3: nothing excluded
ok4 = True
for n in range(4, 6000, 4):
    N = 3*(n*n-1)
    for p in sorted(primes_of(6*n*(n*n-1))):
        if is_padic_square(-N, p):
            ok4 &= hilbert(N, -n, p)*hilbert(n, -1, p) == 1
    ok4 &= not is_padic_square(-N, 2)
print('4 | n, k = n-3 excludes nothing up to 6000:', ok4)
# tables of the paper
t2={4:2,5:2,7:3,8:5,9:7,11:9,12:9,13:9,15:11,16:14,17:13,19:16,20:17,21:17}
t3={13:9,15:11,16:14,17:13,19:16,20:17,21:17,23:19,24:21,25:24,27:25,28:26,29:26,40:38}
t4={17:13,20:17,21:17,32:29,33:30,36:33,37:33,40:38,41:37,44:41,45:41,48:45,49:48,52:50,56:53,57:55,60:57,61:57}
print('table mismatches:', {n:(v,bound(n)) for t in (t2,t3,t4) for n,v in t.items() if bound(n)!=v})
print('bounds 4..61:', {n: bound(n) for n in range(4,62) if n%4!=2})
