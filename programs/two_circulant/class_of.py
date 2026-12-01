#!/usr/bin/env python3
"""The class of sieve3.c that holds a given solution.

usage:  python3 class_of.py design.txt [j]        a design of the two-circulant form, one run per line
        python3 class_of.py solutions_n40.txt [j]  or the SOLUTION lines that sieve.c and sieve3.c print

For each solution it prints the options of sieve3 that search exactly its class: the border (-B), the values
of a (-A), the class modulo 3 (-d) and the number of the class (-c), for third digits fixed on j lags
(default: all).  It is used to test sieve3.c: a known solution must be found again in its class.
"""
import sys, re


def read(path):
    out = []
    rows = []
    for line in open(path):
        m = re.match(r"SOLUTION n=(\d+) u=(-?\d+) r=(-?\d+) a=\[([-\d,]+)\] b=\[([-\d,]+)\]", line.strip())
        if m:
            out.append((int(m.group(1)), int(m.group(2)), int(m.group(3)),
                        [int(v) for v in m.group(4).split(",")], [int(v) for v in m.group(5).split(",")]))
        elif re.match(r"^\s*-?\d+([ ,]+-?\d+)+\s*$", line):
            rows.append([int(v) for v in re.split(r"[ ,]+", line.strip())])
    if rows:
        n, q = len(rows), len(rows[0]) // 2
        assert len(rows[0]) == n - 2 and all(len(r) == n - 2 for r in rows), "not an n x (n-2) design"
        u, r = rows[n - 2][0], rows[n - 2][q]
        assert rows[n - 2] == [u] * q + [r] * q and rows[n - 1] == [r] * q + [-u] * q, "the last two rows are not the border"
        out.append((n, u, r, rows[0][:q], rows[0][q:]))
    return out


def main():
    j = int(sys.argv[2]) if len(sys.argv) > 2 else None
    for n, u, r, a, b in read(sys.argv[1]):
        q = len(a); h = (q - 1) // 2; J = h - 1
        jj = J if j is None else j
        if u < 0:                       # the program takes u > 0: change the sign of both border rows, of a and of b
            u, r, a, b = -u, -r, [-v for v in a], [-v for v in b]
        assert a[0] == -r and b[0] == u, "a[0] = -r and b[0] = u are expected"
        P = lambda x, s: sum(x[t] * x[(t + s) % q] for t in range(q))
        assert all(P(a, s) + P(b, s) == -(u * u + r * r) for s in range(1, h + 1)), "not a solution"
        pa = [P(a, s) % 27 for s in range(1, J + 1)]
        d = sum((p % 3) * 3 ** i for i, p in enumerate(pa))
        c2 = sum((p % 9 // 3) * 3 ** i for i, p in enumerate(pa))
        c3 = sum((p // 9) * 3 ** i for i, p in enumerate(pa[:jj]))
        vals = sorted(set(abs(v) for v in a[1:]))
        mir = lambda x: x if x[1] < x[-1] else [x[0]] + x[:0:-1]
        print("n=%d: -B %d,%d -A %s -d %d -j %d -c %d -n 1" % (n, u, r, ",".join(map(str, vals)), d, jj, c2 * 3 ** jj + c3))
        print("  expected: SOLUTION n=%d u=%d r=%d a=[%s] b=[%s]" % (n, u, r, ",".join(map(str, mir(a))), ",".join(map(str, mir(b)))))


main()
