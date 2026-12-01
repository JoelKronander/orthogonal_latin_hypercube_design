"""Is there an orthogonal Latin hypercube with n runs and n - 2 columns, n odd, 3 not dividing n?

Centred levels -(n-1)/2, ..., (n-1)/2, S = n(n^2-1)/12 the squared length of a column, A = S/n.
As for Theorem 6 (rank one, integer entries, determinant of the completed matrix), a design X with
n - 2 columns satisfies   X X^T = S I - A J - n0 s s^T,   where n = n0 f^2 with n0 squarefree and s is an
integer vector with sum 0 and sum of squares f^2 A that is orthogonal to every column.
For n = 11: S = 110, A = 10, n0 = 11, so sum s_i^2 = 10 and the run i has squared length 100 - 11 s_i^2.

The program lists the vectors s (up to order and sign) and, for each, searches exhaustively for 9 mutually
orthogonal columns that are permutations of the levels and orthogonal to s.

    python3 search11.py [pattern index] [first] [last]     (rows a[first:last] of the fixed run only)
"""
import itertools, sys, time
import numpy as np

n = 11; k = n - 2; m = (n - 1) // 2
L = list(range(-m, m + 1)); S = n * (n * n - 1) // 12; A = S // n; n0 = 11

def patterns():
    out = set()
    def rec(pre, left, sq):
        if len(pre) == n:
            if sq == 0 and sum(pre) == 0: out.add(tuple(sorted(pre, key=lambda v: (-abs(v), -v))))
            return
        b = int(sq ** 0.5)
        lo = -b if not pre else max(-b, -abs(pre[-1]))
        for v in range(-b, b + 1):
            if pre and abs(v) > abs(pre[-1]): continue
            rec(pre + [v], left - 1, sq - v * v)
    rec([], n, A)
    res = []
    for p in sorted(out, reverse=True):
        if S - A - n0 * max(v * v for v in p) < 0: continue
        if tuple(sorted((-v for v in p), key=lambda v: (-abs(v), -v))) in res: continue
        res.append(p)
    return res

PATS = patterns()
if __name__ == '__main__':
    print('n = %d, S = %d, A = %d; vectors s up to order and sign:' % (n, S, A))
    for i, p in enumerate(PATS): print('  pattern %d: %s   squared lengths of the runs: %s' % (i, p, sorted(set(S - A - n0 * v * v for v in p))))

def gram(s):
    s = np.array(s)
    return S * np.eye(n, dtype=np.int64) - A - n0 * np.outer(s, s)

PERM10 = None
def typed_columns(s, r, v):
    """all permutations x of the levels with x[r] = v and s.x = 0, as an int16 array"""
    global PERM10
    if PERM10 is None:
        PERM10 = np.array(list(itertools.permutations(range(n - 1))), dtype=np.int8)
    rest = np.array([u for u in L if u != v], dtype=np.int16)
    others = [i for i in range(n) if i != r]
    so = np.array([s[i] for i in others], dtype=np.int16)
    vals = rest[PERM10]                                   # (10!, 10)
    keep = (vals @ so + s[r] * v) == 0
    vals = vals[keep]
    X = np.empty((len(vals), n), dtype=np.int16)
    X[:, others] = vals; X[:, r] = v
    return X

def search(pi, first=0, last=None, verbose=True):
    s = list(PATS[pi]); G = gram(s)
    r = 0                                                  # the fixed run: the first (largest |s|)
    norm = int(G[r, r])
    # canonical forms of the fixed run: entries >= 0 (negate columns), descending (permute columns)
    rows_a = []
    def rec(pre, left, sq, mx):
        if left == 0:
            if sq == 0: rows_a.append(tuple(pre))
            return
        for v in range(min(mx, int(sq ** 0.5)), -1, -1):
            rec(pre + [v], left - 1, sq - v * v, v)
    rec([], k, norm, m)
    classes = {}
    for i in range(n):
        if i != r: classes.setdefault(s[i], []).append(i)
    T = {}
    found = []; t0 = time.time(); nodes = 0
    for ai, a in enumerate(rows_a[first:last]):
        types = sorted(set(a), reverse=True)
        for v in types:
            if v not in T: T[v] = typed_columns(s, r, v)
        if any(len(T[v]) == 0 for v in types): continue
        need = {v: a.count(v) for v in types}
        A1 = T[a[0]]
        canon = np.ones(len(A1), dtype=bool)
        for cl in classes.values():
            for p, q in zip(cl, cl[1:]): canon &= A1[:, p] < A1[:, q]
        C1 = A1[canon]
        for c1 in C1:
            cand = {}
            ok = True
            for v in types:
                arr = T[v][(T[v] @ c1) == 0]
                cand[v] = arr
                if len(arr) < need[v] - (1 if v == a[0] else 0): ok = False; break
            if not ok: continue
            # depth-first search over the remaining columns, in the order of a
            def dfs(l, chosen, cand):
                nonlocal nodes
                nodes += 1
                if l == k:
                    X = np.array(chosen).T
                    assert (X.T @ X == S * np.eye(k, dtype=np.int64)).all()
                    assert all(sorted(X[:, j].tolist()) == L for j in range(k))
                    assert (X @ X.T == G).all()
                    found.append(X.copy()); return True
                v = a[l]; arr = cand[v]
                remaining = {u: a[l + 1:].count(u) for u in types}
                for p in range(len(arr)):
                    x = arr[p]
                    new = {}; good = True
                    for u in types:
                        if remaining[u] == 0: new[u] = cand[u][:0]; continue
                        base = arr[p + 1:] if u == v else cand[u]
                        nb = base[(base @ x) == 0]
                        if len(nb) < remaining[u]: good = False; break
                        new[u] = nb
                    if good and dfs(l + 1, chosen + [x], new): return True
                return False
            if dfs(1, [c1], cand):
                print('FOUND a design for pattern', pi, 's =', s); print(found[-1]); return found
        if verbose:
            print('  pattern %d: fixed run %d/%d %s done, first columns %d, nodes %d, %.0f s' % (pi, first + ai + 1, len(rows_a), a, len(C1), nodes, time.time() - t0), flush=True)
    return found

if __name__ == '__main__' and len(sys.argv) > 1:
    pi = int(sys.argv[1]); first = int(sys.argv[2]) if len(sys.argv) > 2 else 0; last = int(sys.argv[3]) if len(sys.argv) > 3 else None
    f = search(pi, first, last)
    print('pattern %d rows %s:%s -> designs found: %d' % (pi, first, last, len(f)))
