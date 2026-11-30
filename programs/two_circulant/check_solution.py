#!/usr/bin/env python3
"""Check the SOLUTION lines that vow.c prints, with exact integer arithmetic and no extra packages.

usage:  python3 check_solution.py solutions_n40.txt        (or pipe the lines in on standard input)

For each line it builds the n x (n-2) matrix

         A      B
    X = -B^T    A^T        A = circ(a), B = circ(b), row i of A is a moved i places to the right,
         u      r
         r     -u

and checks that every column is a permutation of the levels -(n-1), -(n-3), ..., n-1 and that any two
different columns have inner product 0.  A design that passes is written to olh<n>_<n-2>_<k>.txt
(one run per line) and to olh<n>_<n-2>_<k>.json.
"""
import sys, re, json


def build(n, u, r, a, b):
    q = len(a)
    A = [[a[(j - i) % q] for j in range(q)] for i in range(q)]
    B = [[b[(j - i) % q] for j in range(q)] for i in range(q)]
    X = [A[i] + B[i] for i in range(q)]
    X += [[-B[j][i] for j in range(q)] + [A[j][i] for j in range(q)] for i in range(q)]
    X.append([u] * q + [r] * q)
    X.append([r] * q + [-u] * q)
    return X


def is_olh(X, n):
    k = len(X[0])
    levels = list(range(-(n - 1), n, 2))
    if len(X) != n or any(len(row) != k for row in X):
        return False, "wrong shape"
    cols = [[X[i][j] for i in range(n)] for j in range(k)]
    for j, c in enumerate(cols):
        if sorted(c) != levels:
            return False, "column %d is not a permutation of the levels" % j
    for i in range(k):
        for j in range(i + 1, k):
            d = sum(x * y for x, y in zip(cols[i], cols[j]))
            if d != 0:
                return False, "columns %d and %d have inner product %d" % (i, j, d)
    return True, "ok"


def main():
    src = open(sys.argv[1]) if len(sys.argv) > 1 else sys.stdin
    seen, good = set(), 0
    for line in src:
        m = re.match(r"SOLUTION n=(\d+) u=(-?\d+) r=(-?\d+) a=\[([-\d,]+)\] b=\[([-\d,]+)\]", line.strip())
        if not m:
            continue
        n, u, r = int(m.group(1)), int(m.group(2)), int(m.group(3))
        a = [int(v) for v in m.group(4).split(",")]
        b = [int(v) for v in m.group(5).split(",")]
        key = (n, u, r, tuple(a), tuple(b))
        if key in seen:
            continue
        seen.add(key)
        X = build(n, u, r, a, b)
        ok, why = is_olh(X, n)
        print("n=%d columns=%d u=%d r=%d a=%s b=%s : %s" % (n, len(X[0]), u, r, a, b, "VALID OLH" if ok else "NOT VALID (" + why + ")"))
        if ok:
            good += 1
            stem = "olh%d_%d_%d" % (n, n - 2, good)
            with open(stem + ".txt", "w") as f:
                for row in X:
                    f.write(" ".join(str(v) for v in row) + "\n")
            json.dump(dict(n=n, k=n - 2, u=u, r=r, a=a, b=b, rows=X), open(stem + ".json", "w"))
            print("   written to %s.txt and %s.json" % (stem, stem))
    print("%d different solution lines, %d valid designs" % (len(seen), good))
    return 0 if good == len(seen) else 1


if __name__ == "__main__":
    sys.exit(main())
