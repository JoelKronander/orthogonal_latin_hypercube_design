import Designs.TwoCirculant52
import Theorem2.Proposition1

/-!
# The design of Proposition 1 with 52 runs

Written by `programs/two_circulant/gen_run52_lean.py`.  The sequences `a`, `b` (the two halves of the
first row) and the border `V`, `W`; the design equals `tcb q f a b V W`; and conditions (i), (ii), (iii)
of Proposition 1 hold, so `two_circulant` says that it is an orthogonal Latin hypercube.
-/

namespace OLHCirc

open OLH

/-- 52 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a52 : ℕ → ℤ := fun t => [-41, -23, 51, -33, -5, -31, 39, 3, 31, -39, 33, 23, -51, 15, 13, -13, 49, 43, -15, -43, -21, -49, -3, 5, 21].getD t 0
def b52 : ℕ → ℤ := fun t => [11, -17, 1, 27, -25, -1, 29, 9, 45, -7, -9, 25, -29, 35, -19, -37, -47, -45, -27, 37, 17, 7, -35, 47, 19].getD t 0
def V52 : ℕ → ℤ := fun t => [11, 41].getD t 0
def W52 : ℕ → ℤ := fun t => [41, -11].getD t 0

/-- The design with 52 runs and 50 columns is the design of Proposition 1 for these sequences. -/
theorem m52_eq_tcb : m52 = tcb 25 2 a52 b52 V52 W52 := by decide +kernel

/-- Proposition 1 applies to it. -/
theorem m52_two_circulant : IsOLH 52 50 m52 := by
  rw [m52_eq_tcb]
  apply two_circulant 25 2 a52 b52 V52 W52
  all_goals decide +kernel

end OLHCirc
