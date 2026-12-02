import Theorem2.Proposition1
import Theorem2.FourBlocks

/-!
# The designs of Theorem 2, and two designs from four circulant blocks

Written by `programs/gen_theorem2_lean.py` from the files in `designs/`.  For each design: its sequences
and its border, as in Appendix A of the paper (for 29 runs in the integer scaling, twice the printed
entries), and conditions (i), (ii) and (iii) of Proposition 1 for them, which the kernel evaluates.  The
two designs from four circulant blocks (`four_blocks_52_56` in `Further.lean`) are not in the paper.
The design is the array of the proposition, `tcb q f a b V W` or `gs q f z a b c d k0 k1 k2 k3`; the
file has no table of rows.
-/

set_option maxRecDepth 100000

namespace OLHCirc

open OLH

/-- 16 runs, 14 columns (Theorem 2): the sequences `a`, `b` and the border `V`, `W`. -/
def a16 : ℕ → ℤ := fun t => [-13, 3, 7, 9, -3, -9, -7].getD t 0
def b16 : ℕ → ℤ := fun t => [1, 5, -11, 15, -5, -15, 11].getD t 0
def V16 : ℕ → ℤ := fun t => [1, 13].getD t 0
def W16 : ℕ → ℤ := fun t => [13, -1].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 16 runs and 14 columns. -/
theorem olh_16_14 : IsOLH 16 14 (tcb 7 2 a16 b16 V16 W16) := by
  apply two_circulant 7 2 a16 b16 V16 W16
  all_goals decide +kernel

/-- The design with 16 runs is a grid design (Section 4.1): `a + i b = (3 + 5 i)(x + i y)`. -/
def x16 : ℕ → ℤ := fun t => [-1, 1, -1, 3, -1, -3, 1].getD t 0
def y16 : ℕ → ℤ := fun t => [2, 0, -2, 0, 0, 0, 2].getD t 0

theorem grid_16_14 : ∀ t, t < 7 →
    a16 t = 3 * x16 t - 5 * y16 t ∧ b16 t = 5 * x16 t + 3 * y16 t := by
  decide +kernel

/-- In every run the entry of column `7 + l` is congruent to 13 times the entry of column `l`
modulo 17. -/
theorem grid_16_14_columns : ∀ l, l < 7 →
    ∀ z ∈ List.zip (col (tcb 7 2 a16 b16 V16 W16) l) (col (tcb 7 2 a16 b16 V16 W16) (7 + l)), (z.2 - 13 * z.1) % 17 = 0 := by
  decide +kernel

/-- 28 runs, 26 columns (Theorem 2): the sequences `a`, `b` and the border `V`, `W`. -/
def a28 : ℕ → ℤ := fun t => [-21, 1, -25, -1, -15, 25, 15, -13, 13, 27, -27, 3, -3].getD t 0
def b28 : ℕ → ℤ := fun t => [9, -17, 19, 17, 23, -19, -23, -11, 11, 5, -5, 7, -7].getD t 0
def V28 : ℕ → ℤ := fun t => [9, 21].getD t 0
def W28 : ℕ → ℤ := fun t => [21, -9].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 28 runs and 26 columns. -/
theorem olh_28_26 : IsOLH 28 26 (tcb 13 2 a28 b28 V28 W28) := by
  apply two_circulant 13 2 a28 b28 V28 W28
  all_goals decide +kernel

/-- The design with 28 runs is a grid design (Section 4.1): `a + i b = (3 + 7 i)(x + i y)`. -/
def x28 : ℕ → ℤ := fun t => [0, -2, 1, 2, 2, -1, -2, -2, 2, 2, -2, 1, -1].getD t 0
def y28 : ℕ → ℤ := fun t => [3, -1, 4, 1, 3, -4, -3, 1, -1, -3, 3, 0, 0].getD t 0

theorem grid_28_26 : ∀ t, t < 13 →
    a28 t = 3 * x28 t - 7 * y28 t ∧ b28 t = 7 * x28 t + 3 * y28 t := by
  decide +kernel

/-- In every run the entry of column `13 + l` is congruent to 12 times the entry of column `l`
modulo 29. -/
theorem grid_28_26_columns : ∀ l, l < 13 →
    ∀ z ∈ List.zip (col (tcb 13 2 a28 b28 V28 W28) l) (col (tcb 13 2 a28 b28 V28 W28) (13 + l)), (z.2 - 12 * z.1) % 29 = 0 := by
  decide +kernel

/-- 29 runs, 26 columns (Theorem 2): the sequences `a`, `b` and the border `V`, `W`. -/
def a29 : ℕ → ℤ := fun t => [2, 8, 28, 6, -2, -8, -28, 4, 18, -10, 10, -6, -4].getD t 0
def b29 : ℕ → ℤ := fun t => [12, -22, -20, 16, 24, 20, -14, 26, 14, -12, -24, 22, -26].getD t 0
def V29 : ℕ → ℤ := fun t => [16, -18, 0].getD t 0
def W29 : ℕ → ℤ := fun t => [-18, -16, 0].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 29 runs and 26 columns. -/
theorem olh_29_26 : IsOLH 29 26 (tcb 13 3 a29 b29 V29 W29) := by
  apply two_circulant 13 3 a29 b29 V29 W29
  all_goals decide +kernel

/-- 40 runs, 38 columns (Theorem 2): the sequences `a`, `b` and the border `V`, `W`. -/
def a40 : ℕ → ℤ := fun t => [-25, -31, 29, 27, -9, -5, -39, 35, 5, 9, 7, 39, -7, 17, -17, -27, -29, -35, 31].getD t 0
def b40 : ℕ → ℤ := fun t => [21, -33, 15, -3, 1, 37, -23, -13, -37, -1, -19, 23, 19, -11, 11, 3, -15, 13, 33].getD t 0
def V40 : ℕ → ℤ := fun t => [21, 25].getD t 0
def W40 : ℕ → ℤ := fun t => [25, -21].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 40 runs and 38 columns. -/
theorem olh_40_38 : IsOLH 40 38 (tcb 19 2 a40 b40 V40 W40) := by
  apply two_circulant 19 2 a40 b40 V40 W40
  all_goals decide +kernel

/-- The design with 40 runs is a grid design (Section 4.1): `a + i b = (1 + 9 i)(x + i y)`. -/
def x40 : ℕ → ℤ := fun t => [2, -4, 2, 0, 0, 4, -3, -1, -4, 0, -2, 3, 2, -1, 1, 0, -2, 1, 4].getD t 0
def y40 : ℕ → ℤ := fun t => [3, 3, -3, -3, 1, 1, 4, -4, -1, -1, -1, -4, 1, -2, 2, 3, 3, 4, -3].getD t 0

theorem grid_40_38 : ∀ t, t < 19 →
    a40 t = 1 * x40 t - 9 * y40 t ∧ b40 t = 9 * x40 t + 1 * y40 t := by
  decide +kernel

/-- In every run the entry of column `19 + l` is congruent to 9 times the entry of column `l`
modulo 41. -/
theorem grid_40_38_columns : ∀ l, l < 19 →
    ∀ z ∈ List.zip (col (tcb 19 2 a40 b40 V40 W40) l) (col (tcb 19 2 a40 b40 V40 W40) (19 + l)), (z.2 - 9 * z.1) % 41 = 0 := by
  decide +kernel

/-- 52 runs, 50 columns (Theorem 2): the sequences `a`, `b` and the border `V`, `W`. -/
def a52 : ℕ → ℤ := fun t => [-41, -23, 51, -33, -5, -31, 39, 3, 31, -39, 33, 23, -51, 15, 13, -13, 49, 43, -15, -43, -21, -49, -3, 5, 21].getD t 0
def b52 : ℕ → ℤ := fun t => [11, -17, 1, 27, -25, -1, 29, 9, 45, -7, -9, 25, -29, 35, -19, -37, -47, -45, -27, 37, 17, 7, -35, 47, 19].getD t 0
def V52 : ℕ → ℤ := fun t => [11, 41].getD t 0
def W52 : ℕ → ℤ := fun t => [41, -11].getD t 0

/-- Proposition 1 applies: an orthogonal Latin hypercube with 52 runs and 50 columns. -/
theorem olh_52_50 : IsOLH 52 50 (tcb 25 2 a52 b52 V52 W52) := by
  apply two_circulant 25 2 a52 b52 V52 W52
  all_goals decide +kernel

/-- 52 runs, 48 columns (four circulant blocks, not in the paper): the four sequences and the four columns of the border. -/
def sa52 : ℕ → ℤ := fun t => [25, -21, 39, -39, 49, 27, -11, 11, -49, 21, 47, -47].getD t 0
def sb52 : ℕ → ℤ := fun t => [9, -33, -29, -3, -9, -1, 29, 17, 3, -17, 1, 33].getD t 0
def sc52 : ℕ → ℤ := fun t => [15, -31, 41, -23, 31, 23, -41, -51, -13, -45, 13, 51].getD t 0
def sd52 : ℕ → ℤ := fun t => [35, 37, -35, -37, -7, 5, -43, -5, 19, 7, -19, 43].getD t 0
def k52_0 : ℕ → ℤ := fun r => [-45, -27, -25, 15].getD r 0
def k52_1 : ℕ → ℤ := fun r => [-27, 45, -15, -25].getD r 0
def k52_2 : ℕ → ℤ := fun r => [-25, -15, 45, -27].getD r 0
def k52_3 : ℕ → ℤ := fun r => [15, -25, -27, -45].getD r 0

/-- `four_circulant` applies: an orthogonal Latin hypercube with 52 runs and 48 columns. -/
theorem olh_52_48 : IsOLH 52 48 (gs 12 4 0 sa52 sb52 sc52 sd52 k52_0 k52_1 k52_2 k52_3) := by
  apply four_circulant 12 4 0 sa52 sb52 sc52 sd52 k52_0 k52_1 k52_2 k52_3 3604
  all_goals decide +kernel

/-- 56 runs, 52 columns (four circulant blocks, not in the paper): the four sequences and the four columns of the border. -/
def sa56 : ℕ → ℤ := fun t => [29, 23, 41, -23, -19, 7, 19, -25, -7, 5, -5, -41, 25].getD t 0
def sb56 : ℕ → ℤ := fun t => [51, -21, -13, -17, 13, 21, -45, 17, 11, 39, 45, -11, -39].getD t 0
def sc56 : ℕ → ℤ := fun t => [27, 49, 43, -49, -9, -33, -53, -1, 1, 53, -43, 9, 33].getD t 0
def sd56 : ℕ → ℤ := fun t => [3, -55, 37, -31, 55, 31, -35, 35, -15, -37, -47, 47, 15].getD t 0
def k56_0 : ℕ → ℤ := fun r => [-29, 3, 27, 51].getD r 0
def k56_1 : ℕ → ℤ := fun r => [-51, -27, 3, -29].getD r 0
def k56_2 : ℕ → ℤ := fun r => [-27, 51, -29, -3].getD r 0
def k56_3 : ℕ → ℤ := fun r => [-3, -29, -51, 27].getD r 0

/-- `four_circulant` applies: an orthogonal Latin hypercube with 56 runs and 52 columns. -/
theorem olh_56_52 : IsOLH 56 52 (gs 13 4 0 sa56 sb56 sc56 sd56 k56_0 k56_1 k56_2 k56_3) := by
  apply four_circulant 13 4 0 sa56 sb56 sc56 sd56 k56_0 k56_1 k56_2 k56_3 4180
  all_goals decide +kernel

end OLHCirc
