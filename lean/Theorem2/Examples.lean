import Theorem2.Proposition1
import Theorem2.Proposition2

/-!
# The designs of Theorem 2

Written by `programs/gen_theorem2_lean.py` from the files in `designs/`.  For each design: its sequences
and its border, as in Appendix A of the paper (for 29 runs in the integer scaling, twice the printed
entries), and conditions (i), (ii) and (iii) of Proposition 1 or 2 for them, which the kernel evaluates.
The design is the array of the proposition, `tcb q f a b V W` or `gs q f z a b c d k0 k1 k2 k3`; the
file has no table of rows.
-/

set_option maxRecDepth 100000

namespace OLHCirc

open OLH

/-- 16 runs, 14 columns (Theorem 2 (a)): the sequences `a`, `b` and the border `V`, `W`. -/
def a16 : ℕ → ℤ := fun t => [-13, -5, -7, 5, -3, 3, 7].getD t 0
def b16 : ℕ → ℤ := fun t => [1, 9, 11, -9, 15, -11, -15].getD t 0
def V16 : ℕ → ℤ := fun t => [1, 13].getD t 0
def W16 : ℕ → ℤ := fun t => [13, -1].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 16 runs and 14 columns. -/
theorem olh_16_14 : IsOLH 16 14 (tcb 7 2 a16 b16 V16 W16) := by
  apply two_circulant 7 2 a16 b16 V16 W16
  all_goals decide +kernel

/-- 28 runs, 26 columns (Theorem 2 (a)): the sequences `a`, `b` and the border `V`, `W`. -/
def a28 : ℕ → ℤ := fun t => [1, 5, 7, -5, -11, -3, -21, 11, 15, 3, -1, -7, -15].getD t 0
def b28 : ℕ → ℤ := fun t => [9, 27, -13, 23, 19, 25, -27, -23, 13, -25, 17, -19, -17].getD t 0
def V28 : ℕ → ℤ := fun t => [9, 21].getD t 0
def W28 : ℕ → ℤ := fun t => [21, -9].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 28 runs and 26 columns. -/
theorem olh_28_26 : IsOLH 28 26 (tcb 13 2 a28 b28 V28 W28) := by
  apply two_circulant 13 2 a28 b28 V28 W28
  all_goals decide +kernel

/-- 29 runs, 26 columns (Theorem 2 (a)): the sequences `a`, `b` and the border `V`, `W`. -/
def a29 : ℕ → ℤ := fun t => [2, 8, 28, 6, -2, -8, -28, 4, 18, -10, 10, -6, -4].getD t 0
def b29 : ℕ → ℤ := fun t => [12, -22, -20, 16, 24, 20, -14, 26, 14, -12, -24, 22, -26].getD t 0
def V29 : ℕ → ℤ := fun t => [16, -18, 0].getD t 0
def W29 : ℕ → ℤ := fun t => [-18, -16, 0].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 29 runs and 26 columns. -/
theorem olh_29_26 : IsOLH 29 26 (tcb 13 3 a29 b29 V29 W29) := by
  apply two_circulant 13 3 a29 b29 V29 W29
  all_goals decide +kernel

/-- 40 runs, 38 columns (Theorem 2 (a)): the sequences `a`, `b` and the border `V`, `W`. -/
def a40 : ℕ → ℤ := fun t => [29, -3, -31, -39, -11, 31, -17, 39, -21, 17, 27, 5, 11, 3, -5, -27, 21, -23, 23].getD t 0
def b40 : ℕ → ℤ := fun t => [15, 1, -9, 33, 9, -7, 7, 19, -25, 35, 25, -37, -35, -1, -19, -13, -33, 37, 13].getD t 0
def V40 : ℕ → ℤ := fun t => [15, -29].getD t 0
def W40 : ℕ → ℤ := fun t => [-29, -15].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 40 runs and 38 columns. -/
theorem olh_40_38 : IsOLH 40 38 (tcb 19 2 a40 b40 V40 W40) := by
  apply two_circulant 19 2 a40 b40 V40 W40
  all_goals decide +kernel

/-- 52 runs, 50 columns (Theorem 2 (a)): the sequences `a`, `b` and the border `V`, `W`. -/
def a52 : ℕ → ℤ := fun t => [-41, -23, 51, -33, -5, -31, 39, 3, 31, -39, 33, 23, -51, 15, 13, -13, 49, 43, -15, -43, -21, -49, -3, 5, 21].getD t 0
def b52 : ℕ → ℤ := fun t => [11, -17, 1, 27, -25, -1, 29, 9, 45, -7, -9, 25, -29, 35, -19, -37, -47, -45, -27, 37, 17, 7, -35, 47, 19].getD t 0
def V52 : ℕ → ℤ := fun t => [11, 41].getD t 0
def W52 : ℕ → ℤ := fun t => [41, -11].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 52 runs and 50 columns. -/
theorem olh_52_50 : IsOLH 52 50 (tcb 25 2 a52 b52 V52 W52) := by
  apply two_circulant 25 2 a52 b52 V52 W52
  all_goals decide +kernel

/-- 52 runs, 48 columns (Theorem 2 (b)): the four sequences and the four columns of the border. -/
def sa52 : ℕ → ℤ := fun t => [25, -21, 39, -39, 49, 27, -11, 11, -49, 21, 47, -47].getD t 0
def sb52 : ℕ → ℤ := fun t => [9, -33, -29, -3, -9, -1, 29, 17, 3, -17, 1, 33].getD t 0
def sc52 : ℕ → ℤ := fun t => [15, -31, 41, -23, 31, 23, -41, -51, -13, -45, 13, 51].getD t 0
def sd52 : ℕ → ℤ := fun t => [35, 37, -35, -37, -7, 5, -43, -5, 19, 7, -19, 43].getD t 0
def k52_0 : ℕ → ℤ := fun r => [-45, -27, -25, 15].getD r 0
def k52_1 : ℕ → ℤ := fun r => [-27, 45, -15, -25].getD r 0
def k52_2 : ℕ → ℤ := fun r => [-25, -15, 45, -27].getD r 0
def k52_3 : ℕ → ℤ := fun r => [15, -25, -27, -45].getD r 0

/-- Proposition 2 applies: an orthogonal Latin hypercube with 52 runs and 48 columns. -/
theorem olh_52_48 : IsOLH 52 48 (gs 12 4 0 sa52 sb52 sc52 sd52 k52_0 k52_1 k52_2 k52_3) := by
  apply four_circulant 12 4 0 sa52 sb52 sc52 sd52 k52_0 k52_1 k52_2 k52_3 3604
  all_goals decide +kernel

/-- 56 runs, 52 columns (Theorem 2 (b)): the four sequences and the four columns of the border. -/
def sa56 : ℕ → ℤ := fun t => [29, 23, 41, -23, -19, 7, 19, -25, -7, 5, -5, -41, 25].getD t 0
def sb56 : ℕ → ℤ := fun t => [51, -21, -13, -17, 13, 21, -45, 17, 11, 39, 45, -11, -39].getD t 0
def sc56 : ℕ → ℤ := fun t => [27, 49, 43, -49, -9, -33, -53, -1, 1, 53, -43, 9, 33].getD t 0
def sd56 : ℕ → ℤ := fun t => [3, -55, 37, -31, 55, 31, -35, 35, -15, -37, -47, 47, 15].getD t 0
def k56_0 : ℕ → ℤ := fun r => [-29, 3, 27, 51].getD r 0
def k56_1 : ℕ → ℤ := fun r => [-51, -27, 3, -29].getD r 0
def k56_2 : ℕ → ℤ := fun r => [-27, 51, -29, -3].getD r 0
def k56_3 : ℕ → ℤ := fun r => [-3, -29, -51, 27].getD r 0

/-- Proposition 2 applies: an orthogonal Latin hypercube with 56 runs and 52 columns. -/
theorem olh_56_52 : IsOLH 56 52 (gs 13 4 0 sa56 sb56 sc56 sd56 k56_0 k56_1 k56_2 k56_3) := by
  apply four_circulant 13 4 0 sa56 sb56 sc56 sd56 k56_0 k56_1 k56_2 k56_3 4180
  all_goals decide +kernel

end OLHCirc
