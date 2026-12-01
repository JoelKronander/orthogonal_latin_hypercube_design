import Designs.TwoCirculant40
import Designs.TwoCirculant40b
import Designs.TwoCirculant40c
import Designs.TwoCirculant40d
import Theorem2.Proposition1

/-!
# The designs of Proposition 1 with 40 runs

Written by `programs/two_circulant/gen_examples1.py`.  For each of the four designs: the sequences
`a`, `b` (the two halves of its first row) and the border `V`, `W`; the design equals
`tcb q f a b V W`; and conditions (i), (ii), (iii) of Proposition 1 hold, so `two_circulant` says that
it is an orthogonal Latin hypercube.
-/

namespace OLHCirc

open OLH

/-- 40 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a40 : ℕ → ℤ := fun t => [29, -3, -31, -39, -11, 31, -17, 39, -21, 17, 27, 5, 11, 3, -5, -27, 21, -23, 23].getD t 0
def b40 : ℕ → ℤ := fun t => [15, 1, -9, 33, 9, -7, 7, 19, -25, 35, 25, -37, -35, -1, -19, -13, -33, 37, 13].getD t 0
def V40 : ℕ → ℤ := fun t => [15, -29].getD t 0
def W40 : ℕ → ℤ := fun t => [-29, -15].getD t 0

/-- The design with 40 runs and 38 columns is the design of Proposition 1 for these sequences. -/
theorem m40_eq_tcb : m40 = tcb 19 2 a40 b40 V40 W40 := by decide +kernel

/-- Proposition 1 applies to it. -/
theorem m40_two_circulant : IsOLH 40 38 m40 := by
  rw [m40_eq_tcb]
  apply two_circulant 19 2 a40 b40 V40 W40
  all_goals decide +kernel

/-- 40 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a40b : ℕ → ℤ := fun t => [29, -11, 23, -17, 31, 17, -21, 21, 39, -39, -5, -23, 5, -27, 11, 27, -31, -3, 3].getD t 0
def b40b : ℕ → ℤ := fun t => [15, -13, -1, 25, 33, 35, -35, -33, -37, -9, -7, 19, -25, 7, 37, -19, 13, 1, 9].getD t 0
def V40b : ℕ → ℤ := fun t => [15, -29].getD t 0
def W40b : ℕ → ℤ := fun t => [-29, -15].getD t 0

/-- The design with 40 runs and 38 columns is the design of Proposition 1 for these sequences. -/
theorem m40b_eq_tcb : m40b = tcb 19 2 a40b b40b V40b W40b := by decide +kernel

/-- Proposition 1 applies to it. -/
theorem m40b_two_circulant : IsOLH 40 38 m40b := by
  rw [m40b_eq_tcb]
  apply two_circulant 19 2 a40b b40b V40b W40b
  all_goals decide +kernel

/-- 40 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a40c : ℕ → ℤ := fun t => [29, 11, -39, 27, 31, -21, -23, -3, 3, 17, 21, 23, -31, -11, -5, -27, 5, -17, 39].getD t 0
def b40c : ℕ → ℤ := fun t => [15, -7, 13, 7, -33, 37, 9, -19, -35, -13, -37, 19, -1, -9, 25, -25, 33, 1, 35].getD t 0
def V40c : ℕ → ℤ := fun t => [15, -29].getD t 0
def W40c : ℕ → ℤ := fun t => [-29, -15].getD t 0

/-- The design with 40 runs and 38 columns is the design of Proposition 1 for these sequences. -/
theorem m40c_eq_tcb : m40c = tcb 19 2 a40c b40c V40c W40c := by decide +kernel

/-- Proposition 1 applies to it. -/
theorem m40c_two_circulant : IsOLH 40 38 m40c := by
  rw [m40c_eq_tcb]
  apply two_circulant 19 2 a40c b40c V40c W40c
  all_goals decide +kernel

/-- 40 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a40d : ℕ → ℤ := fun t => [29, -31, 3, -39, -11, 27, -23, 11, 21, 23, 17, 5, -5, 39, -3, -27, -17, 31, -21].getD t 0
def b40d : ℕ → ℤ := fun t => [15, -37, -13, -9, 35, 37, 19, 25, -33, -7, 33, -35, -25, 7, -1, -19, 1, 13, 9].getD t 0
def V40d : ℕ → ℤ := fun t => [15, -29].getD t 0
def W40d : ℕ → ℤ := fun t => [-29, -15].getD t 0

/-- The design with 40 runs and 38 columns is the design of Proposition 1 for these sequences. -/
theorem m40d_eq_tcb : m40d = tcb 19 2 a40d b40d V40d W40d := by decide +kernel

/-- Proposition 1 applies to it. -/
theorem m40d_two_circulant : IsOLH 40 38 m40d := by
  rw [m40d_eq_tcb]
  apply two_circulant 19 2 a40d b40d V40d W40d
  all_goals decide +kernel

end OLHCirc
