# n = 2^m, any m: complex two-block array.  A = al + be z^h, B = (ga + de z^h) z^s with Gaussian integers whose real and
# imaginary parts are the weights +-2^i (or 0), al*conj(be) + ga*conj(de) = 0.  R' = real form of [[A, B], [-B*, A*]]
# over the cyclic group of F_(2^(m-2))^*, rows = functionals (eps, kappa_eps th^i) of F_2^2 + F_(2^(m-2)).
import sys, random, itertools
import numpy as np
PRIM = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}
def field(deg):
    poly = PRIM[deg]; Q = (1 << deg) - 1; pw = [1]
    for _ in range(Q - 1):
        v = pw[-1] << 1
        if v >> deg & 1: v ^= poly
        pw.append(v)
    return pw
def quads(m):
    out = []; W = [1 << i for i in range(m)]
    for slots in itertools.permutations(range(8), m):
        if slots[0] != 0: continue
        for sg in itertools.product((1, -1), repeat=m - 1):
            v = [0] * 8
            for s, w, g in zip(slots, W, (1,) + sg): v[s] = g * w
            al, be, ga, de = (complex(v[0], v[1]), complex(v[2], v[3]), complex(v[4], v[5]), complex(v[6], v[7]))
            if al * be.conjugate() + ga * de.conjugate() == 0: out.append((al, be, ga, de))
    return out
def build(m, pw, al, be, ga, de, h, s, kap):
    Q = len(pw); n = 1 << m
    CA = np.zeros((Q, Q), dtype=complex); CB = np.zeros((Q, Q), dtype=complex)
    for i in range(Q):
        CA[i, i] += al; CA[i, (i + h) % Q] += be; CB[i, (i + s) % Q] += ga; CB[i, (i + s + h) % Q] += de
    M = np.block([[CA, CB], [-CB.conj().T, CA.conj().T]])
    R = np.block([[M.real, -M.imag], [M.imag, M.real]]).round().astype(np.int64)
    if not (R.T @ R == ((4 ** m - 1) // 3) * np.eye(4 * Q, dtype=np.int64)).all(): return None
    fun = [(e << (m - 2)) | pw[(i + kap[e]) % Q] for e in range(4) for i in range(Q)]
    par = np.array([[bin(x & f).count("1") & 1 for f in fun] for x in range(n)])
    return (1 - 2 * par) @ R
def is_olh(X):
    n = X.shape[0]; G = X.T @ X; lev = list(range(-(n - 1), n, 2))
    return all(sorted(X[:, j].tolist()) == lev for j in range(X.shape[1])) and bool((G - np.diag(np.diag(G)) == 0).all())
if __name__ == "__main__":
    m = int(sys.argv[1]); pw = field(m - 2); Q = len(pw); rng = random.Random(5)
    qs = quads(m); print("m =", m, ": weight patterns with al*conj(be) + ga*conj(de) = 0:", len(qs), flush=True)
    for t in range(1, int(sys.argv[2]) + 1):
        if not qs: break
        al, be, ga, de = rng.choice(qs); h = rng.randrange(1, Q); s = rng.randrange(Q); kap = [0] + [rng.randrange(Q) for _ in range(3)]
        X = build(m, pw, al, be, ga, de, h, s, kap)
        if X is not None and is_olh(X):
            print("  OLH", X.shape, "after", t, "tries:  al, be, ga, de =", al, be, ga, de, " h, s, kappa =", h, s, kap)
            np.save(f"cito{1<<m}.npy", X); break
    else: print("  nothing found")
