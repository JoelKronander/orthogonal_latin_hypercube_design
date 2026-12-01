"""The vectors s that `odd_vector_olh` (lean/Theorem6/General.lean) allows for a design with n runs and
n - 2 columns: odd integers s_1, ..., s_n with sum 0 and sum of squares n b^2, where (n^2 - 1)/3 = a b^2
with a squarefree.  Listed up to the order of the runs.

    python3 patterns28.py 28

n = 28: (n^2 - 1)/3 = 261 = 29 * 3^2, so the squares sum to 252.  There are 66 multisets of absolute
values and 1469 choices of signs; the first is s = +-3 (two classes, every run of squared length 6786),
and in each of the other 65 some s_i is +-1 (a run of squared length 7018)."""
import sys
from functools import lru_cache
n = int(sys.argv[1]) if len(sys.argv) > 1 else 28
A = (n * n - 1) // 3
b2 = 1; a = A; p = 2
while p * p <= a:
    while a % (p * p) == 0: a //= p * p; b2 *= p * p
    p += 1
target = n * b2
print('n =', n, ' A =', A, '= %d * %d' % (a, b2), ' sum of squares', target)
vals = [v for v in range(1, int(target ** 0.5) + 1, 2)]
# multisets of absolute values: counts c_v with sum c_v = n, sum c_v v^2 = target
sols = []
def rec(i, left_n, left_sq, cur):
    if i == len(vals):
        if left_n == 0 and left_sq == 0: sols.append(dict(cur))
        return
    v = vals[i]
    c = 0
    while c <= left_n and c * v * v <= left_sq:
        # remaining entries are at least the next value in absolute value... (they can be any remaining values)
        if c: cur[v] = c
        rec(i + 1, left_n - c, left_sq - c * v * v, cur)
        cur.pop(v, None)
        c += 1
rec(0, n, target, {})
print(len(sols), 'multisets of absolute values')
total_signed = 0; feasible = []
for s in sols:
    # signed versions: for each value v with count c choose k_v positive; need sum (2k_v - c_v) v = 0
    items = sorted(s.items())
    cnt = 0
    def rec2(i, acc, ks):
        global cnt
        if i == len(items):
            if acc == 0: cnt += 1
            return
        v, c = items[i]
        for k in range(c + 1): rec2(i + 1, acc + (2 * k - c) * v, ks + [k])
    rec2(0, 0, [])
    if cnt:
        feasible.append((s, cnt)); total_signed += cnt
print(len(feasible), 'multisets admit signs with sum zero;', total_signed, 'signed patterns (', (total_signed + 1) // 2, 'up to overall sign, counting the symmetric ones once )')
for s, c in feasible[:60]:
    print('  ', ' '.join('%d^%d' % (v, k) for v, k in sorted(s.items())), '  signed versions:', c,
          '  shortest/longest run^2: %d / %d' % ((n - 1) * A - a * max(s) ** 2, (n - 1) * A - a * min(s) ** 2))
