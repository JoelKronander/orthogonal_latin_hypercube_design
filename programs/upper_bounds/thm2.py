from math import isqrt
def vp(m,p):
    a=0
    while m%p==0: m//=p; a+=1
    return a,m
def leg(u,p): return 1 if pow(u%p,(p-1)//2,p)==1 else -1
def hilbert(a,b,p):
    al,u=vp(a,p); be,v=vp(b,p)
    if p==2:
        e=lambda x: ((x-1)//2)%2
        w=lambda x: ((x*x-1)//8)%2
        return -1 if (e(u)*e(v)+al*w(v)+be*w(u))%2 else 1
    s=1
    if (al*be*((p-1)//2))%2: s=-s
    if be%2: s*=leg(u,p)
    if al%2: s*=leg(v,p)
    return s
def is_padic_square(m,p):
    if m==0: return False
    al,u=vp(abs(m),p); u = u if m>0 else -u
    if al%2: return False
    if p==2: return u%8==1
    return leg(u,p)==1
def primes_of(m):
    m=abs(m); ps=set(); d=2
    while d*d<=m:
        if m%d==0:
            ps.add(d)
            while m%d==0: m//=d
        d+=1
    if m>1: ps.add(m)
    return ps
def is_square(m): return m>=0 and isqrt(m)**2==m
def excluded(n,k):
    S=3*n*(n*n-1)                      # square class of n(n^2-1)/12
    Sk = S if k%2 else 1               # square class of S^k
    delta = n*Sk
    ps = primes_of(6*n*(n*n-1))
    def R(p):
        r = hilbert(Sk,-n,p)*hilbert(n,-1,p)
        if (k*(k-1)//2)%2: r*=hilbert(S,-1,p)
        return r
    d = n-1-k
    if d==0:
        # delta must be a rational square, all R_p=+1; plus Corollary 2(1): odd n not divisible by 3 (integrality)
        sq = is_square(delta) if True else None
        # delta up to squares: reduce
        dd=delta; 
        for p in primes_of(dd):
            a,_=vp(dd,p)
            if a%2: return True
        if any(R(p)==-1 for p in ps): return True
        if n%2==1 and n%3==0: return True
        if n%2==0: return True          # covered above for 4|n by delta; n=2 mod 4 not considered
        return False
    if d==1: return any(R(p)==-1 for p in ps)
    if d==2: return any(is_padic_square(-delta,p) and R(p)==-1 for p in ps)
    return False
def bound(n):
    for k in (n-1,n-2,n-3):
        if not excluded(n,k): return k
    return n-4
if __name__=="__main__":
    tab={4:2,5:2,7:3,8:5,9:7,11:9,12:9,13:9,15:11,16:14,17:13,19:16,20:17,21:17}
    print("small table mismatches:", {n:(v,bound(n)) for n,v in tab.items() if bound(n)!=v})
    t42={13:9,15:11,16:14,17:13,19:16,20:17,21:17,23:19,24:21,25:24,27:25,28:26,29:26,40:38}
    print("4.2 table mismatches:", {n:(v,bound(n)) for n,v in t42.items() if bound(n)!=v})
    t44={17:13,20:17,21:17,32:29,33:30,36:33,37:33,40:38,41:37,44:41,45:41,48:45,49:48,52:50,56:53,57:55,60:57,61:57}
    print("4.4 table mismatches:", {n:(v,bound(n)) for n,v in t44.items() if bound(n)!=v})
    from collections import Counter
    c=Counter(); ones=[]
    for n in range(4,400):
        if n%4==2: continue
        b=bound(n); c[n-b]+=1
        if n-b==1: ones.append(n)
    print("run sizes:", sum(c.values()), "bound n-1:",c[1],ones,"n-2:",c[2],"n-3:",c[3],"n-4:",c[4])
    # Corollary 2 (2),(3)
    print("n=5 mod 8 all <= n-3:", all(bound(n)<=n-3 for n in range(5,2000,8)), "| n=7 mod 8 all <= n-4:", all(bound(n)<=n-4 for n in range(7,2000,8)))
    # multiples of 4: Theorem 1
    def two_sq(m):
        for p in primes_of(m):
            a,_=vp(m,p)
            if p%4==3 and a%2: return False
        return True
    ok=[n for n in range(4,401,4) if two_sq(3*(n*n-1))]
    print("multiples of 4 up to 400 allowed:", len(ok), ok)
    print("Theorem 2 bound agrees with Theorem 1 on multiples of 4 up to 400:", all(bound(n)==(n-2 if n in ok else n-3) for n in range(4,401,4)))
    print("all multiples of 12 excluded:", all(not two_sq(3*(n*n-1)) for n in range(12,5000,12)))
    print("next allowed after 52:", [n for n in range(56,130,4) if two_sq(3*(n*n-1))])
