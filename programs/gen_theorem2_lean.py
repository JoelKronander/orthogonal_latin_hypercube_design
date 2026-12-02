"""Writes lean/Theorem2/Examples.lean: the seven designs of Theorem 2 as designs of Propositions 1 and 2.

    python3 gen_theorem2_lean.py [output file]

For each design the Lean file has its sequences and its border, taken from the files in ../designs, and
the statement that conditions (i), (ii) and (iii) of the proposition hold, which the Lean kernel
evaluates.  The file has no table of rows: the design is the array of the proposition.  Before writing,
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

T = ['import Theorem2.Proposition1', 'import Theorem2.Proposition2', '', '/-!', '# The designs of Theorem 2', '',
     'Written by `programs/gen_theorem2_lean.py` from the files in `designs/`.  For each design: its sequences',
     'and its border, as in Appendix A of the paper (for 29 runs in the integer scaling, twice the printed',
     'entries), and conditions (i), (ii) and (iii) of Proposition 1 or 2 for them, which the kernel evaluates.',
     'The design is the array of the proposition, `tcb q f a b V W` or `gs q f z a b c d k0 k1 k2 k3`; the',
     'file has no table of rows.', '-/', '', 'set_option maxRecDepth 100000', '', 'namespace OLHCirc', '', 'open OLH', '']

for n, k in [(16, 14), (28, 26), (29, 26), (40, 38), (52, 50)]:
    X = design(n, k); q = k // 2; f = n - 2 * q
    a, b = X[0][:q], X[0][q:]
    V = [X[2 * q + r][0] for r in range(f)]; W = [X[2 * q + r][q] for r in range(f)]
    assert two_circulant(q, a, b, list(zip(V, W))) == X, (n, k)
    t = str(n)
    T += [f'/-- {n} runs, {k} columns (Theorem 2 (a)): the sequences `a`, `b` and the border `V`, `W`. -/',
          f'def a{t} : ℕ → ℤ := fun t => {fl(a)}.getD t 0',
          f'def b{t} : ℕ → ℤ := fun t => {fl(b)}.getD t 0',
          f'def V{t} : ℕ → ℤ := fun t => {fl(V)}.getD t 0',
          f'def W{t} : ℕ → ℤ := fun t => {fl(W)}.getD t 0', '',
          f'/-- Proposition 1 applies: an orthogonal Latin hypercube with {n} runs and {k} columns. -/',
          f'theorem olh_{n}_{k} : IsOLH {n} {k} (tcb {q} {f} a{t} b{t} V{t} W{t}) := by',
          f'  apply two_circulant {q} {f} a{t} b{t} V{t} W{t}',
          '  all_goals decide +kernel', '']

FC = {(e['n'], e['k']): e for e in four_circulant_file()}
for n, k in [(52, 48), (56, 52)]:
    e = FC[(n, k)]; q = e['block_order']
    a, b, c, d = e['sequences']; K = e['border']; f = len(K); z = n - 4 * q - f
    assert n % 2 == 0 and z == 0 and four_circulant(n, q, a, b, c, d, K) == e['rows'], (n, k)
    rho = sum(K[r][0] ** 2 for r in range(f))
    t = str(n); args = f'sa{t} sb{t} sc{t} sd{t} k{t}_0 k{t}_1 k{t}_2 k{t}_3'
    T.append(f'/-- {n} runs, {k} columns (Theorem 2 (b)): the four sequences and the four columns of the border. -/')
    T += [f'def s{nm}{t} : ℕ → ℤ := fun t => {fl(s)}.getD t 0' for nm, s in zip('abcd', (a, b, c, d))]
    T += [f'def k{t}_{j} : ℕ → ℤ := fun r => {fl([K[r][j] for r in range(f)])}.getD r 0' for j in range(4)]
    T += ['', f'/-- Proposition 2 applies: an orthogonal Latin hypercube with {n} runs and {k} columns. -/',
          f'theorem olh_{n}_{k} : IsOLH {n} {k} (gs {q} {f} {z} {args}) := by',
          f'  apply four_circulant {q} {f} {z} {args} {rho}',
          '  all_goals decide +kernel', '']
T += ['end OLHCirc', '']
open(out, 'w').write('\n'.join(T))
print('written', out)
