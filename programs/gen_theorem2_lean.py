"""Writes lean/Theorem2/Examples.lean: the five designs of Theorem 2 as designs of Proposition 1, and two designs from four circulant blocks.

    python3 gen_theorem2_lean.py [output file]

For each design the Lean file has its sequences and its border, taken from the files in ../designs, and
the statement that conditions (i), (ii) and (iii) of the proposition hold, which the Lean kernel
evaluates.  For the grid designs with 16, 28 and 40 runs (Section 4.1) it also has the sequences x, y and the
statements that a + i b = (e + g i)(x + i y) and that column q + l is I times column l modulo n + 1.  The file has no table of rows: the design is the array of the proposition.  Before writing,
the script rebuilds each design from the sequences and compares it with the file in ../designs.
Running it again gives the same file.
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'designs'))
from designs import design, four_circulant_file
from check_designs import two_circulant, four_circulant

out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'lean', 'Theorem2', 'Examples.lean')
fl = lambda v: '[' + ', '.join(str(x) for x in v) + ']'

T = ['import Theorem2.Proposition1', 'import Theorem2.FourBlocks', '', '/-!', '# The designs of Theorem 2, and two designs from four circulant blocks', '',
     'Written by `programs/gen_theorem2_lean.py` from the files in `designs/`.  For each design: its sequences',
     'and its border, as in Appendix A of the paper (for 29 runs in the integer scaling, twice the printed',
     'entries), and conditions (i), (ii) and (iii) of Proposition 1 for them, which the kernel evaluates.  The',
     'two designs from four circulant blocks (`four_blocks_52_56` in `Further.lean`) are not in the paper.',
     'The design is the array of the proposition, `tcb q f a b V W` or `gs q f z a b c d k0 k1 k2 k3`; the',
     'file has no table of rows.', '-/', '', 'set_option maxRecDepth 100000', '', 'namespace OLHCirc', '', 'open OLH', '']

GRID = {(16, 14): (3, 5, 13, 17), (28, 26): (3, 7, 12, 29), (40, 38): (1, 9, 9, 41)}      # grid designs: e, g, I, p (Proposition 2)
for n, k in [(16, 14), (28, 26), (29, 26), (40, 38), (52, 50)]:
    X = design(n, k); q = k // 2; f = n - 2 * q
    a, b = X[0][:q], X[0][q:]
    V = [X[2 * q + r][0] for r in range(f)]; W = [X[2 * q + r][q] for r in range(f)]
    assert two_circulant(q, a, b, list(zip(V, W))) == X, (n, k)
    t = str(n)
    T += [f'/-- {n} runs, {k} columns (Theorem 2): the sequences `a`, `b` and the border `V`, `W`. -/',
          f'def a{t} : ℕ → ℤ := fun t => {fl(a)}.getD t 0',
          f'def b{t} : ℕ → ℤ := fun t => {fl(b)}.getD t 0',
          f'def V{t} : ℕ → ℤ := fun t => {fl(V)}.getD t 0',
          f'def W{t} : ℕ → ℤ := fun t => {fl(W)}.getD t 0', '',
          f'/-- Proposition 1 applies: an orthogonal Latin hypercube with {n} runs and {k} columns. -/',
          f'theorem olh_{n}_{k} : IsOLH {n} {k} (tcb {q} {f} a{t} b{t} V{t} W{t}) := by',
          f'  apply two_circulant {q} {f} a{t} b{t} V{t} W{t}',
          '  all_goals decide +kernel', '']
    if (n, k) in GRID:
        e, g, I, p = GRID[(n, k)]; N = e * e + g * g
        xs = [(c * e + d * g) // N for c, d in zip(a, b)]; ys = [(d * e - c * g) // N for c, d in zip(a, b)]
        assert all(c == e * s - g * w and d == g * s + e * w for c, d, s, w in zip(a, b, xs, ys))
        assert N == 2 * p == 2 * (n + 1) and (I * I + 1) % p == 0 and (g - I * e) % p == 0
        D = f'tcb {q} {f} a{t} b{t} V{t} W{t}'
        T += [f'/-- The design with {n} runs is a grid design (Section 4.1): `a + i b = ({e} + {g} i)(x + i y)`. -/',
              f'def x{t} : ℕ → ℤ := fun t => {fl(xs)}.getD t 0',
              f'def y{t} : ℕ → ℤ := fun t => {fl(ys)}.getD t 0', '',
              f'theorem grid_{n}_{k} : ∀ t, t < {q} →',
              f'    a{t} t = {e} * x{t} t - {g} * y{t} t ∧ b{t} t = {g} * x{t} t + {e} * y{t} t := by',
              '  decide +kernel', '',
              f'/-- In every run the entry of column `{q} + l` is congruent to {I} times the entry of column `l`',
              f'modulo {p}. -/',
              f'theorem grid_{n}_{k}_columns : ∀ l, l < {q} →',
              f'    ∀ z ∈ List.zip (col ({D}) l) (col ({D}) ({q} + l)), (z.2 - {I} * z.1) % {p} = 0 := by',
              '  decide +kernel', '']

FC = {(e['n'], e['k']): e for e in four_circulant_file()}
for n, k in [(52, 48), (56, 52)]:
    e = FC[(n, k)]; q = e['block_order']
    a, b, c, d = e['sequences']; K = e['border']; f = len(K); z = n - 4 * q - f
    assert n % 2 == 0 and z == 0 and four_circulant(n, q, a, b, c, d, K) == e['rows'], (n, k)
    rho = sum(K[r][0] ** 2 for r in range(f))
    t = str(n); args = f'sa{t} sb{t} sc{t} sd{t} k{t}_0 k{t}_1 k{t}_2 k{t}_3'
    T.append(f'/-- {n} runs, {k} columns (four circulant blocks, not in the paper): the four sequences and the four columns of the border. -/')
    T += [f'def s{nm}{t} : ℕ → ℤ := fun t => {fl(s)}.getD t 0' for nm, s in zip('abcd', (a, b, c, d))]
    T += [f'def k{t}_{j} : ℕ → ℤ := fun r => {fl([K[r][j] for r in range(f)])}.getD r 0' for j in range(4)]
    T += ['', f'/-- `four_circulant` applies: an orthogonal Latin hypercube with {n} runs and {k} columns. -/',
          f'theorem olh_{n}_{k} : IsOLH {n} {k} (gs {q} {f} {z} {args}) := by',
          f'  apply four_circulant {q} {f} {z} {args} {rho}',
          '  all_goals decide +kernel', '']
T += ['end OLHCirc', '']
open(out, 'w').write('\n'.join(T))
print('written', out)
