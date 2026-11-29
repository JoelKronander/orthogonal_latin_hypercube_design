import OLH_many
import OLH_circulant

/-!
# The designs from two circulant blocks are designs of Proposition 2, and so are the eight further designs: 15 to 29 runs

Written by `programs/two_circulant/gen_prop2_examples.py`.  For each design: the sequences `a`, `b`
(the two halves of its first row) and the border `V`, `W`; the design equals `tcb q f a b V W`; and
conditions (i), (ii), (iii) of Proposition 2 hold, so `prop2` gives the design again.

No `sorry`, no `native_decide`.
-/

namespace OLHCirc

open OLH

/-- 15 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a15 : ℕ → ℤ := fun t => [2, 6, -2, 12, -12].getD t 0
def b15 : ℕ → ℤ := fun t => [4, 8, -14, -10, 14].getD t 0
def V15 : ℕ → ℤ := fun t => [4, 8, -10, -6, 0].getD t 0
def W15 : ℕ → ℤ := fun t => [10, -8, 0, -4, -6].getD t 0

/-- The design with 15 runs and 10 columns is the design of Proposition 2 for these sequences. -/
theorem m15_eq_tcb : m15 = tcb 5 5 a15 b15 V15 W15 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m15_prop2 : IsOLH 15 10 m15 := by
  rw [m15_eq_tcb]
  apply prop2 5 5 a15 b15 V15 W15
  all_goals decide +kernel

#print axioms m15_prop2

/-- 16 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a16 : ℕ → ℤ := fun t => [-13, -5, -7, 5, -3, 3, 7].getD t 0
def b16 : ℕ → ℤ := fun t => [1, 9, 11, -9, 15, -11, -15].getD t 0
def V16 : ℕ → ℤ := fun t => [1, 13].getD t 0
def W16 : ℕ → ℤ := fun t => [13, -1].getD t 0

/-- The design with 16 runs and 14 columns is the design of Proposition 2 for these sequences. -/
theorem m16_eq_tcb : m16 = tcb 7 2 a16 b16 V16 W16 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m16_prop2 : IsOLH 16 14 m16 := by
  rw [m16_eq_tcb]
  apply prop2 7 2 a16 b16 V16 W16
  all_goals decide +kernel

#print axioms m16_prop2

/-- 17 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a17 : ℕ → ℤ := fun t => [4, -14, 14, 16, -16].getD t 0
def b17 : ℕ → ℤ := fun t => [2, -6, -12, 12, 8].getD t 0
def V17 : ℕ → ℤ := fun t => [2, -6, 8, -4, 10, -10, 0].getD t 0
def W17 : ℕ → ℤ := fun t => [-2, 6, 10, -10, -8, 0, -4].getD t 0

/-- The design with 17 runs and 10 columns is the design of Proposition 2 for these sequences. -/
theorem m17_eq_tcb : m17 = tcb 5 7 a17 b17 V17 W17 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m17_prop2 : IsOLH 17 10 m17 := by
  rw [m17_eq_tcb]
  apply prop2 5 7 a17 b17 V17 W17
  all_goals decide +kernel

#print axioms m17_prop2

/-- 19 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a19 : ℕ → ℤ := fun t => [2, -2, 8, -18, 18, 12, -12].getD t 0
def b19 : ℕ → ℤ := fun t => [4, -6, -14, 0, -16, 14, 16].getD t 0
def V19 : ℕ → ℤ := fun t => [4, -6, -8, 10, -10].getD t 0
def W19 : ℕ → ℤ := fun t => [-10, -8, -4, 6, 10].getD t 0

/-- The design with 19 runs and 14 columns is the design of Proposition 2 for these sequences. -/
theorem m19_eq_tcb : m19 = tcb 7 5 a19 b19 V19 W19 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m19_prop2 : IsOLH 19 14 m19 := by
  rw [m19_eq_tcb]
  apply prop2 7 5 a19 b19 V19 W19
  all_goals decide +kernel

#print axioms m19_prop2

/-- 20 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a20 : ℕ → ℤ := fun t => [7, 13, -17, 17, -13].getD t 0
def b20 : ℕ → ℤ := fun t => [1, 15, 19, -19, -15].getD t 0
def V20 : ℕ → ℤ := fun t => [1, 3, -3, 5, -5, -7, 9, -9, 11, -11].getD t 0
def W20 : ℕ → ℤ := fun t => [-1, 3, -3, 5, 9, 11, -5, -9, -7, -11].getD t 0

/-- The design with 20 runs and 10 columns is the design of Proposition 2 for these sequences. -/
theorem m20_eq_tcb : m20 = tcb 5 10 a20 b20 V20 W20 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m20_prop2 : IsOLH 20 10 m20 := by
  rw [m20_eq_tcb]
  apply prop2 5 10 a20 b20 V20 W20
  all_goals decide +kernel

#print axioms m20_prop2

/-- 23 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a23 : ℕ → ℤ := fun t => [2, 8, -16, 14, -2, 16, 0, -14, -8].getD t 0
def b23 : ℕ → ℤ := fun t => [4, 6, -18, 20, -22, -20, 18, 22, 12].getD t 0
def V23 : ℕ → ℤ := fun t => [4, 6, 12, 10, -10].getD t 0
def W23 : ℕ → ℤ := fun t => [-12, 10, -6, -4, -10].getD t 0

/-- The design with 23 runs and 18 columns is the design of Proposition 2 for these sequences. -/
theorem m23_eq_tcb : m23 = tcb 9 5 a23 b23 V23 W23 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m23_prop2 : IsOLH 23 18 m23 := by
  rw [m23_eq_tcb]
  apply prop2 9 5 a23 b23 V23 W23
  all_goals decide +kernel

#print axioms m23_prop2

/-- 24 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a24 : ℕ → ℤ := fun t => [1, 3, -3, -1, 19, 15, -15, -19, 9].getD t 0
def b24 : ℕ → ℤ := fun t => [7, -11, 17, -23, -21, -17, 23, -13, 21].getD t 0
def V24 : ℕ → ℤ := fun t => [7, -11, -13, 5, -5, -9].getD t 0
def W24 : ℕ → ℤ := fun t => [-7, 13, -9, 11, 5, -5].getD t 0

/-- The design with 24 runs and 18 columns is the design of Proposition 2 for these sequences. -/
theorem m24_eq_tcb : m24 = tcb 9 6 a24 b24 V24 W24 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m24_prop2 : IsOLH 24 18 m24 := by
  rw [m24_eq_tcb]
  apply prop2 9 6 a24 b24 V24 W24
  all_goals decide +kernel

#print axioms m24_prop2

/-- 25 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a25 : ℕ → ℤ := fun t => [2, -2, 4, 14, 22, 10, -4, -10, -22].getD t 0
def b25 : ℕ → ℤ := fun t => [12, 16, -18, 20, -24, 24, 18, -16, -20].getD t 0
def V25 : ℕ → ℤ := fun t => [12, 6, -6, 8, -8, -14, 0].getD t 0
def W25 : ℕ → ℤ := fun t => [-12, -6, -8, 0, 8, -14, 6].getD t 0

/-- The design with 25 runs and 18 columns is the design of Proposition 2 for these sequences. -/
theorem m25_eq_tcb : m25 = tcb 9 7 a25 b25 V25 W25 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m25_prop2 : IsOLH 25 18 m25 := by
  rw [m25_eq_tcb]
  apply prop2 9 7 a25 b25 V25 W25
  all_goals decide +kernel

#print axioms m25_prop2

/-- 27 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a27 : ℕ → ℤ := fun t => [2, -2, 4, -10, 18, -4, -18, 10, 16, -16, 8].getD t 0
def b27 : ℕ → ℤ := fun t => [6, -14, 26, 22, 24, -24, -20, -22, 20, -26, 0].getD t 0
def V27 : ℕ → ℤ := fun t => [6, -14, -8, 12, -12].getD t 0
def W27 : ℕ → ℤ := fun t => [12, -8, 14, -12, -6].getD t 0

/-- The design with 27 runs and 22 columns is the design of Proposition 2 for these sequences. -/
theorem m27_eq_tcb : m27 = tcb 11 5 a27 b27 V27 W27 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m27_prop2 : IsOLH 27 22 m27 := by
  rw [m27_eq_tcb]
  apply prop2 11 5 a27 b27 V27 W27
  all_goals decide +kernel

#print axioms m27_prop2

/-- 28 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a28 : ℕ → ℤ := fun t => [1, 5, 7, -5, -11, -3, -21, 11, 15, 3, -1, -7, -15].getD t 0
def b28 : ℕ → ℤ := fun t => [9, 27, -13, 23, 19, 25, -27, -23, 13, -25, 17, -19, -17].getD t 0
def V28 : ℕ → ℤ := fun t => [9, 21].getD t 0
def W28 : ℕ → ℤ := fun t => [21, -9].getD t 0

/-- The design with 28 runs and 26 columns is the design of Proposition 2 for these sequences. -/
theorem m28_eq_tcb : m28 = tcb 13 2 a28 b28 V28 W28 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m28_prop2 : IsOLH 28 26 m28 := by
  rw [m28_eq_tcb]
  apply prop2 13 2 a28 b28 V28 W28
  all_goals decide +kernel

#print axioms m28_prop2

/-- 29 runs: the sequences `a`, `b` and the border `V`, `W`. -/
def a29 : ℕ → ℤ := fun t => [2, 8, 28, 6, -2, -8, -28, 4, 18, -10, 10, -6, -4].getD t 0
def b29 : ℕ → ℤ := fun t => [12, -22, -20, 16, 24, 20, -14, 26, 14, -12, -24, 22, -26].getD t 0
def V29 : ℕ → ℤ := fun t => [16, -18, 0].getD t 0
def W29 : ℕ → ℤ := fun t => [-18, -16, 0].getD t 0

/-- The design with 29 runs and 26 columns is the design of Proposition 2 for these sequences. -/
theorem m29_eq_tcb : m29 = tcb 13 3 a29 b29 V29 W29 := by decide +kernel

/-- Proposition 2 applies to it. -/
theorem m29_prop2 : IsOLH 29 26 m29 := by
  rw [m29_eq_tcb]
  apply prop2 13 3 a29 b29 V29 W29
  all_goals decide +kernel

#print axioms m29_prop2

end OLHCirc
