# Numerical check of the lemma  k*(q^d) >= floor((q^d-1)/(d(q-1))) * k*(q)  (q prime here):
# columns  D(x,(m,j)) = sum_r q^r * phi_j( L(alpha^(dm+r) x) ),  L a fixed non-zero F_q-linear functional on F_{q^d}.
import itertools, numpy as np
def field(q, d):
    def mulx(v, f):
        c = v[-1]; w = [0] + list(v[:-1])
        return tuple((w[i] - c * f[i]) % q for i in range(d))
    for f in itertools.product(range(q), repeat=d):
        if f[0] == 0: continue
        v = tuple([1] + [0] * (d - 1)); seen = 1; w = mulx(v, f)
        while w != v and seen <= q ** d: w = mulx(w, f); seen += 1
        if seen == q ** d - 1: return f, mulx
def base(q):
    lev = list(range(-(q - 1), q, 2)); c1 = tuple(lev); best = [c1]
    cand = [p for p in itertools.permutations(lev) if sum(a * b for a, b in zip(c1, p)) == 0]
    for p in cand:
        if all(sum(a * b for a, b in zip(p, c)) == 0 for c in best): best.append(p)
    return [list(c) for c in best]
def lemma(q, d):
    cols = base(q); f, mulx = field(q, d); N = (q ** d - 1) // (q - 1); t = N // d
    elems = list(itertools.product(range(q), repeat=d)); pw = [tuple([1] + [0] * (d - 1))]
    for _ in range(t * d): pw.append(mulx(pw[-1], f))
    def mul(u, v):
        r = (0,) * d; cur = v
        for i in range(d):
            if u[i]: r = tuple((r[k] + u[i] * cur[k]) % q for k in range(d))
            cur = mulx(cur, f)
        return r
    D = []
    for m in range(t):
        L = [[mul(pw[d * m + r], x)[0] for x in elems] for r in range(d)]
        for phi in cols: D.append([sum(q ** r * phi[L[r][i]] for r in range(d)) for i in range(len(elems))])
    X = np.array(D, dtype=np.int64).T; n = q ** d; lev = list(range(-(n - 1), n, 2)); G = X.T @ X
    ok = all(sorted(X[:, j].tolist()) == lev for j in range(X.shape[1])) and bool((G - np.diag(np.diag(G)) == 0).all())
    print(f"q={q} d={d}: {n} runs, {X.shape[1]} columns (base design with {len(cols)} columns):", "OLH" if ok else "FAILED")
for q, d in [(3, 2), (3, 3), (3, 4), (3, 5), (5, 2), (5, 3), (7, 2), (7, 3)]: lemma(q, d)

# Lemma 2: an orthogonal array OA(s^2, 2f, s, 2) gives an OLH(s^2, 2f) by pairing columns (a, b) -> (s a + b, -a + s b).
def lemma2(s, oa):
    phi = [2 * t - (s - 1) for t in range(s)]; f = len(oa) // 2; cols = []
    for i in range(f):
        a = np.array([phi[v] for v in oa[2 * i]]); b = np.array([phi[v] for v in oa[2 * i + 1]])
        cols += [s * a + b, -a + s * b]
    X = np.array(cols).T; G = X.T @ X; lev = list(range(-(s * s - 1), s * s, 2))
    ok = all(sorted(X[:, j].tolist()) == lev for j in range(X.shape[1])) and bool((G - np.diag(np.diag(G)) == 0).all())
    print(f"s={s}: {s*s} runs, {X.shape[1]} columns:", "OLH" if ok else "FAILED")
def oa_prime(s):      # s prime: columns x, y, x + a y
    P = [(x, y) for x in range(s) for y in range(s)]
    return [[x for x, y in P], [y for x, y in P]] + [[(x + a * y) % s for x, y in P] for a in range(1, s)]
lemma2(5, oa_prime(5)); lemma2(7, oa_prime(7))
P6 = [(x, y) for x in range(6) for y in range(6)]          # s = 6: one Latin square, so three columns; two are used
lemma2(6, [[x for x, y in P6], [y for x, y in P6], [(x + y) % 6 for x, y in P6]])
