#!/usr/bin/env python3
"""Writes lean/Theorem3/ArrayExamples.lean: the designs with 2^m runs and 2^m - 4 columns of Theorem 3 (d).

    python3 gen_array_lean.py [output file]

For m = 3, 6, 7, 10, 11, 12 the file has the shift register of the field with 2^(m-2) elements and the four
rows of the 4 x 4 array of Proposition 5: for each of the four blocks the terms (weight, exponent), with the
shift of the block added to the exponent.  Lean evaluates the conditions of Proposition 5 for them
(`array_isOLH` in lean/Theorem3/Array.lean).  The sequences and the shifts are those of check_pow2_n4.py,
which builds the same designs as full matrices and checks them against the definition; running this script
again gives the same file.
"""
import os, sys
from check_pow2_n4 import PRIM, array4, array2, real_form, gauss_pair, CASES

HERE = os.path.dirname(os.path.abspath(__file__))
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'lean', 'Theorem3', 'ArrayExamples.lean')
PRIM = dict(PRIM); PRIM[1] = 0b11                                  # x + 1: the field with two elements, tau = 1
cases = [(3, 'the weights 1, 2 and 4', array4({0: 1}, {0: 2}, {0: 4}), [0, 0, 0, 0])]
cases += [c for c in CASES if c[0] in (6, 7, 10, 11, 12)]

T = ['import Theorem3.Array', '', '/-!', '# The designs of Theorem 3 (d): `2^m − 4` columns for `2^m` runs', '',
     'Written by `programs/rule/gen_array_lean.py`.  For each `m`: the coefficients `c` of the shift register',
     '(`τ^r = Σ c_i τ^i`, `r = m − 2`) and the four rows of the array of Proposition 5, each with the terms',
     '(weight, exponent) of its four blocks; the shift of a block is added to its exponents.  The kernel',
     'evaluates the conditions of `array_isOLH` for them.  The file has no table of rows of a design.', '-/', '',
     'set_option maxRecDepth 1000000', '', 'namespace OLHArr', '', 'open OLH', '']
for m, name, Mc, kap in cases:
    M = real_form(Mc); r = m - 2; Q = (1 << r) - 1; n = 1 << m
    c = [(PRIM[r] >> i) & 1 for i in range(r)]
    rows = []
    for row in M:
        blocks = []
        for b in range(4):
            terms = sorted(((e + kap[b]) % Q, v) for e, v in row[b].items())
            blocks.append('[' + ', '.join(f'({v}, {e})' for e, v in terms) + ']')
        rows.append('(' + ', '.join(blocks) + ')')
    T += [f'/-- {n} runs, {n - 4} columns: {name}.  The field with {1 << r} elements: `τ^{r} = '
          + ' + '.join(('1' if i == 0 else 'τ' if i == 1 else f'τ^{i}') for i in range(r) if c[i]) + '`. -/',
          f'def c{m} : List Bool := [' + ', '.join('true' if x else 'false' for x in c) + ']', '',
          f'def rows{m} : List Row :=', '  [' + ',\n   '.join(rows) + ']', '',
          f'/-- Proposition 5 applies: an orthogonal Latin hypercube with {n} runs and {n - 4} columns. -/',
          f'theorem olh_{n}_{n - 4} : IsOLH {n} {n - 4} (design {m} (arraySpecs (sv c{m}) {Q} rows{m})) :=',
          f'  array_isOLH {r} {Q} c{m} rows{m} (by decide +kernel) (by decide +kernel) (by decide +kernel)',
          '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)', '']
T += ['end OLHArr', '']
open(out, 'w').write('\n'.join(T))
print('wrote', os.path.relpath(out), 'for m =', [c[0] for c in cases])
