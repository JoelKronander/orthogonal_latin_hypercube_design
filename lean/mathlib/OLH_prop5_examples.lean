import FC17_d
import FC20_d
import FC21_d
import FC25_d
import FC29_d
import FC31_d
import FC32_d
import FC33_d
import FC35_d
import FC36_d
import FC37_d
import FC39_d
import FC40_d
import FC41_d
import FC43_d
import FC44_d
import FC45_d
import FC47_d
import FC48_d
import FC49_d
import FC51_d
import FC52_d
import FC53_d
import FC55_d
import FC56_d
import FC57_d
import FC59_d
import FC60_d
import FC61_d
import OLH_circulant4

/-!
# The designs from four circulant blocks are designs of Proposition 5

Written by `programs/four_circulant/gen_prop5_examples.py`.  For each of the 29 designs: its four
sequences and the four columns of its border (in the integer scaling); the design equals
`gs q f z a b c d k0 k1 k2 k3`; and conditions (i), (ii), (iii) of Proposition 5 hold, so `prop5`
gives the design again.

No `sorry`, no `native_decide`.
-/

set_option maxRecDepth 100000

namespace OLHCirc

open OLH

/-- 17 runs: the four sequences and the four columns of the border. -/
def a17 : ℕ → ℤ := fun t => [2, -4, 4].getD t 0
def b17 : ℕ → ℤ := fun t => [12, -10, 10].getD t 0
def c17 : ℕ → ℤ := fun t => [8, -16, 16].getD t 0
def d17 : ℕ → ℤ := fun t => [14, -6, 6].getD t 0
def k17_0 : ℕ → ℤ := fun r => [-2, 12, 8, 14].getD r 0
def k17_1 : ℕ → ℤ := fun r => [-12, -2, 14, -8].getD r 0
def k17_2 : ℕ → ℤ := fun r => [-8, -14, -2, 12].getD r 0
def k17_3 : ℕ → ℤ := fun r => [-14, 8, -12, -2].getD r 0

theorem fc17_eq_gs : fc17 = gs 3 4 1 a17 b17 c17 d17 k17_0 k17_1 k17_2 k17_3 := by decide +kernel

theorem olh_17_12_prop5 : IsOLH 17 12 fc17 := by
  rw [fc17_eq_gs]
  apply prop5 3 4 1 a17 b17 c17 d17 k17_0 k17_1 k17_2 k17_3 408
  all_goals decide +kernel

#print axioms olh_17_12_prop5

/-- 20 runs: the four sequences and the four columns of the border. -/
def a20 : ℕ → ℤ := fun t => [5, 1, 9].getD t 0
def b20 : ℕ → ℤ := fun t => [15, 17, -17].getD t 0
def c20 : ℕ → ℤ := fun t => [11, 19, -19].getD t 0
def d20 : ℕ → ℤ := fun t => [13, 7, -7].getD t 0
def k20_0 : ℕ → ℤ := fun r => [-5, 11, 13, 15, -1, -9, 3, -3].getD r 0
def k20_1 : ℕ → ℤ := fun r => [-15, 13, -11, -5, 3, -3, -9, -1].getD r 0
def k20_2 : ℕ → ℤ := fun r => [-11, -5, 15, -13, -3, 3, -1, -9].getD r 0
def k20_3 : ℕ → ℤ := fun r => [-13, -15, -5, 11, -9, -1, -3, 3].getD r 0

theorem fc20_eq_gs : fc20 = gs 3 8 0 a20 b20 c20 d20 k20_0 k20_1 k20_2 k20_3 := by decide +kernel

theorem olh_20_12_prop5 : IsOLH 20 12 fc20 := by
  rw [fc20_eq_gs]
  apply prop5 3 8 0 a20 b20 c20 d20 k20_0 k20_1 k20_2 k20_3 640
  all_goals decide +kernel

#print axioms olh_20_12_prop5

/-- 21 runs: the four sequences and the four columns of the border. -/
def a21 : ℕ → ℤ := fun t => [-6, 2, 8].getD t 0
def b21 : ℕ → ℤ := fun t => [18, 16, -16].getD t 0
def c21 : ℕ → ℤ := fun t => [12, 20, -20].getD t 0
def d21 : ℕ → ℤ := fun t => [14, 10, -10].getD t 0
def k21_0 : ℕ → ℤ := fun r => [6, 12, 14, 18, -2, -8, 4, -4].getD r 0
def k21_1 : ℕ → ℤ := fun r => [-18, 14, -12, 6, 4, -4, -8, -2].getD r 0
def k21_2 : ℕ → ℤ := fun r => [-12, 6, 18, -14, -4, 4, -2, -8].getD r 0
def k21_3 : ℕ → ℤ := fun r => [-14, -18, 6, 12, -8, -2, -4, 4].getD r 0

theorem fc21_eq_gs : fc21 = gs 3 8 1 a21 b21 c21 d21 k21_0 k21_1 k21_2 k21_3 := by decide +kernel

theorem olh_21_12_prop5 : IsOLH 21 12 fc21 := by
  rw [fc21_eq_gs]
  apply prop5 3 8 1 a21 b21 c21 d21 k21_0 k21_1 k21_2 k21_3 800
  all_goals decide +kernel

#print axioms olh_21_12_prop5

/-- 25 runs: the four sequences and the four columns of the border. -/
def a25 : ℕ → ℤ := fun t => [20, 16, 2, -16].getD t 0
def b25 : ℕ → ℤ := fun t => [4, 22, 10, -22].getD t 0
def c25 : ℕ → ℤ := fun t => [8, -6, 24, -24].getD t 0
def d25 : ℕ → ℤ := fun t => [12, 18, 14, -18].getD t 0
def k25_0 : ℕ → ℤ := fun r => [-20, 4, 8, 12, -6, -2, 10, 14].getD r 0
def k25_1 : ℕ → ℤ := fun r => [-8, 12, -20, -4, -2, 6, 14, -10].getD r 0
def k25_2 : ℕ → ℤ := fun r => [-12, -8, 4, -20, 10, -14, 6, -2].getD r 0
def k25_3 : ℕ → ℤ := fun r => [-4, -20, -12, 8, -14, -10, -2, -6].getD r 0

theorem fc25_eq_gs : fc25 = gs 4 8 1 a25 b25 c25 d25 k25_0 k25_1 k25_2 k25_3 := by decide +kernel

theorem olh_25_16_prop5 : IsOLH 25 16 fc25 := by
  rw [fc25_eq_gs]
  apply prop5 4 8 1 a25 b25 c25 d25 k25_0 k25_1 k25_2 k25_3 960
  all_goals decide +kernel

#print axioms olh_25_16_prop5

/-- 29 runs: the four sequences and the four columns of the border. -/
def a29 : ℕ → ℤ := fun t => [6, -2, -22, 2, 22, -28].getD t 0
def b29 : ℕ → ℤ := fun t => [-12, 10, -14, -10, -16, 16].getD t 0
def c29 : ℕ → ℤ := fun t => [8, -20, -24, 20, -8, 24].getD t 0
def d29 : ℕ → ℤ := fun t => [18, -18, -26, -4, 26, 4].getD t 0
def k29_0 : ℕ → ℤ := fun r => [-14, -12, -6, 28].getD r 0
def k29_1 : ℕ → ℤ := fun r => [-6, 28, 14, 12].getD r 0
def k29_2 : ℕ → ℤ := fun r => [-12, -14, 28, -6].getD r 0
def k29_3 : ℕ → ℤ := fun r => [28, -6, 12, 14].getD r 0

theorem fc29_eq_gs : fc29 = gs 6 4 1 a29 b29 c29 d29 k29_0 k29_1 k29_2 k29_3 := by decide +kernel

theorem olh_29_24_prop5 : IsOLH 29 24 fc29 := by
  rw [fc29_eq_gs]
  apply prop5 6 4 1 a29 b29 c29 d29 k29_0 k29_1 k29_2 k29_3 1160
  all_goals decide +kernel

#print axioms olh_29_24_prop5

/-- 31 runs: the four sequences and the four columns of the border. -/
def a31 : ℕ → ℤ := fun t => [4, -22, 20, -8, 22, 0].getD t 0
def b31 : ℕ → ℤ := fun t => [16, 30, -14, 14, -24, -30].getD t 0
def c31 : ℕ → ℤ := fun t => [18, -18, -10, 10, -2, 2].getD t 0
def d31 : ℕ → ℤ := fun t => [26, -26, -28, 6, 28, -6].getD t 0
def k31_0 : ℕ → ℤ := fun r => [-4, 8, -20, 16, -24, 12, -12].getD r 0
def k31_1 : ℕ → ℤ := fun r => [-12, -4, 8, 24, 12, -16, -20].getD r 0
def k31_2 : ℕ → ℤ := fun r => [-12, 8, 16, -20, -4, 12, -24].getD r 0
def k31_3 : ℕ → ℤ := fun r => [24, -16, -12, -4, 12, 8, -20].getD r 0

theorem fc31_eq_gs : fc31 = gs 6 7 0 a31 b31 c31 d31 k31_0 k31_1 k31_2 k31_3 := by decide +kernel

theorem olh_31_24_prop5 : IsOLH 31 24 fc31 := by
  rw [fc31_eq_gs]
  apply prop5 6 7 0 a31 b31 c31 d31 k31_0 k31_1 k31_2 k31_3 1600
  all_goals decide +kernel

#print axioms olh_31_24_prop5

/-- 32 runs: the four sequences and the four columns of the border. -/
def a32 : ℕ → ℤ := fun t => [5, 25, 1, -1, -25, -29, 29].getD t 0
def b32 : ℕ → ℤ := fun t => [21, -23, -19, 17, 19, 23, -17].getD t 0
def c32 : ℕ → ℤ := fun t => [13, -11, 11, 9, -9, -31, 31].getD t 0
def d32 : ℕ → ℤ := fun t => [27, 3, -7, 7, -3, 15, -15].getD t 0
def k32_0 : ℕ → ℤ := fun r => [-5, 21, 13, 27].getD r 0
def k32_1 : ℕ → ℤ := fun r => [-21, -5, 27, -13].getD r 0
def k32_2 : ℕ → ℤ := fun r => [-13, -27, -5, 21].getD r 0
def k32_3 : ℕ → ℤ := fun r => [-27, 13, -21, -5].getD r 0

theorem fc32_eq_gs : fc32 = gs 7 4 0 a32 b32 c32 d32 k32_0 k32_1 k32_2 k32_3 := by decide +kernel

theorem olh_32_28_prop5 : IsOLH 32 28 fc32 := by
  rw [fc32_eq_gs]
  apply prop5 7 4 0 a32 b32 c32 d32 k32_0 k32_1 k32_2 k32_3 1364
  all_goals decide +kernel

#print axioms olh_32_28_prop5

/-- 33 runs: the four sequences and the four columns of the border. -/
def a33 : ℕ → ℤ := fun t => [2, -28, 14, -26, -14, 28, 26].getD t 0
def b33 : ℕ → ℤ := fun t => [24, 16, -18, -16, 20, -20, 18].getD t 0
def c33 : ℕ → ℤ := fun t => [4, 32, -12, -8, -32, 8, 12].getD t 0
def d33 : ℕ → ℤ := fun t => [30, -6, 6, -10, 22, 10, -22].getD t 0
def k33_0 : ℕ → ℤ := fun r => [-2, 24, 4, 30].getD r 0
def k33_1 : ℕ → ℤ := fun r => [-24, -2, 30, -4].getD r 0
def k33_2 : ℕ → ℤ := fun r => [-4, -30, -2, 24].getD r 0
def k33_3 : ℕ → ℤ := fun r => [-30, 4, -24, -2].getD r 0

theorem fc33_eq_gs : fc33 = gs 7 4 1 a33 b33 c33 d33 k33_0 k33_1 k33_2 k33_3 := by decide +kernel

theorem olh_33_28_prop5 : IsOLH 33 28 fc33 := by
  rw [fc33_eq_gs]
  apply prop5 7 4 1 a33 b33 c33 d33 k33_0 k33_1 k33_2 k33_3 1496
  all_goals decide +kernel

#print axioms olh_33_28_prop5

/-- 35 runs: the four sequences and the four columns of the border. -/
def a35 : ℕ → ℤ := fun t => [2, 0, 32, -32, -30, -10, 30].getD t 0
def b35 : ℕ → ℤ := fun t => [12, 22, -26, 24, -22, -6, 6].getD t 0
def c35 : ℕ → ℤ := fun t => [14, 18, -8, 8, 20, -20, -18].getD t 0
def d35 : ℕ → ℤ := fun t => [-16, 28, -28, -34, -4, 4, 34].getD t 0
def k35_0 : ℕ → ℤ := fun r => [-2, 10, 12, 24, -26, 14, -16].getD r 0
def k35_1 : ℕ → ℤ := fun r => [10, 26, -16, -24, -14, -2, -12].getD r 0
def k35_2 : ℕ → ℤ := fun r => [16, -2, -14, 12, 24, 10, -26].getD r 0
def k35_3 : ℕ → ℤ := fun r => [-24, 14, 10, -12, 16, 26, -2].getD r 0

theorem fc35_eq_gs : fc35 = gs 7 7 0 a35 b35 c35 d35 k35_0 k35_1 k35_2 k35_3 := by decide +kernel

theorem olh_35_28_prop5 : IsOLH 35 28 fc35 := by
  rw [fc35_eq_gs]
  apply prop5 7 7 0 a35 b35 c35 d35 k35_0 k35_1 k35_2 k35_3 1952
  all_goals decide +kernel

#print axioms olh_35_28_prop5

/-- 36 runs: the four sequences and the four columns of the border. -/
def a36 : ℕ → ℤ := fun t => [-23, -19, -13, 9, 13, 19, 1].getD t 0
def b36 : ℕ → ℤ := fun t => [35, 33, -33, 25, -25, -29, 29].getD t 0
def c36 : ℕ → ℤ := fun t => [5, -21, 31, 21, -31, -7, 7].getD t 0
def d36 : ℕ → ℤ := fun t => [11, 17, -15, 27, -17, 15, -27].getD t 0
def k36_0 : ℕ → ℤ := fun r => [5, 11, 23, 35, -1, -9, 3, -3].getD r 0
def k36_1 : ℕ → ℤ := fun r => [11, -5, -35, 23, 3, -3, -9, -1].getD r 0
def k36_2 : ℕ → ℤ := fun r => [23, 35, -5, -11, -3, 3, -1, -9].getD r 0
def k36_3 : ℕ → ℤ := fun r => [-35, 23, -11, 5, -9, -1, -3, 3].getD r 0

theorem fc36_eq_gs : fc36 = gs 7 8 0 a36 b36 c36 d36 k36_0 k36_1 k36_2 k36_3 := by decide +kernel

theorem olh_36_28_prop5 : IsOLH 36 28 fc36 := by
  rw [fc36_eq_gs]
  apply prop5 7 8 0 a36 b36 c36 d36 k36_0 k36_1 k36_2 k36_3 2000
  all_goals decide +kernel

#print axioms olh_36_28_prop5

/-- 37 runs: the four sequences and the four columns of the border. -/
def a37 : ℕ → ℤ := fun t => [-30, -20, -10, 10, 2, 20, 8].getD t 0
def b37 : ℕ → ℤ := fun t => [28, -24, 32, 36, 24, -36, -32].getD t 0
def c37 : ℕ → ℤ := fun t => [12, 6, -22, -6, 22, 34, -34].getD t 0
def d37 : ℕ → ℤ := fun t => [16, 18, -14, 14, -26, 26, -18].getD t 0
def k37_0 : ℕ → ℤ := fun r => [12, 16, 28, 30, -2, -8, 4, -4].getD r 0
def k37_1 : ℕ → ℤ := fun r => [16, -12, 30, -28, 4, -4, -8, -2].getD r 0
def k37_2 : ℕ → ℤ := fun r => [30, 28, -16, -12, -4, 4, -2, -8].getD r 0
def k37_3 : ℕ → ℤ := fun r => [-28, 30, 12, -16, -8, -2, -4, 4].getD r 0

theorem fc37_eq_gs : fc37 = gs 7 8 1 a37 b37 c37 d37 k37_0 k37_1 k37_2 k37_3 := by decide +kernel

theorem olh_37_28_prop5 : IsOLH 37 28 fc37 := by
  rw [fc37_eq_gs]
  apply prop5 7 8 1 a37 b37 c37 d37 k37_0 k37_1 k37_2 k37_3 2184
  all_goals decide +kernel

#print axioms olh_37_28_prop5

/-- 39 runs: the four sequences and the four columns of the border. -/
def a39 : ℕ → ℤ := fun t => [28, 0, -32, -6, 34, 6, 32, -34].getD t 0
def b39 : ℕ → ℤ := fun t => [4, -36, -8, -18, -10, 36, 18, 10].getD t 0
def c39 : ℕ → ℤ := fun t => [20, -30, 24, 30, -14, -26, 26, 14].getD t 0
def d39 : ℕ → ℤ := fun t => [16, -22, 22, 38, -2, -16, 2, -38].getD t 0
def k39_0 : ℕ → ℤ := fun r => [-28, 4, -8, 20, 24, 12, -12].getD r 0
def k39_1 : ℕ → ℤ := fun r => [-24, -20, 8, 12, -28, -12, -4].getD r 0
def k39_2 : ℕ → ℤ := fun r => [-12, -8, -24, -20, 12, -28, 4].getD r 0
def k39_3 : ℕ → ℤ := fun r => [-4, -28, 24, -12, 20, 8, 12].getD r 0

theorem fc39_eq_gs : fc39 = gs 8 7 0 a39 b39 c39 d39 k39_0 k39_1 k39_2 k39_3 := by decide +kernel

theorem olh_39_32_prop5 : IsOLH 39 32 fc39 := by
  rw [fc39_eq_gs]
  apply prop5 8 7 0 a39 b39 c39 d39 k39_0 k39_1 k39_2 k39_3 2128
  all_goals decide +kernel

#print axioms olh_39_32_prop5

/-- 40 runs: the four sequences and the four columns of the border. -/
def a40 : ℕ → ℤ := fun t => [27, 13, -29, 29, -13, -9, -21, 9, 21].getD t 0
def b40 : ℕ → ℤ := fun t => [37, 15, 1, 35, 23, -35, -1, -15, -23].getD t 0
def c40 : ℕ → ℤ := fun t => [5, -11, 17, -7, 25, 7, -25, 11, -17].getD t 0
def d40 : ℕ → ℤ := fun t => [3, 31, -31, 19, 33, -39, -33, -19, 39].getD t 0
def k40_0 : ℕ → ℤ := fun r => [-27, 3, 5, 37].getD r 0
def k40_1 : ℕ → ℤ := fun r => [-37, -5, 3, -27].getD r 0
def k40_2 : ℕ → ℤ := fun r => [-5, 37, -27, -3].getD r 0
def k40_3 : ℕ → ℤ := fun r => [-3, -27, -37, 5].getD r 0

theorem fc40_eq_gs : fc40 = gs 9 4 0 a40 b40 c40 d40 k40_0 k40_1 k40_2 k40_3 := by decide +kernel

theorem olh_40_36_prop5 : IsOLH 40 36 fc40 := by
  rw [fc40_eq_gs]
  apply prop5 9 4 0 a40 b40 c40 d40 k40_0 k40_1 k40_2 k40_3 2132
  all_goals decide +kernel

#print axioms olh_40_36_prop5

/-- 41 runs: the four sequences and the four columns of the border. -/
def a41 : ℕ → ℤ := fun t => [10, -18, 8, -6, 6, -8, 18, -12, 12].getD t 0
def b41 : ℕ → ℤ := fun t => [20, 36, 26, -36, -26, -24, 30, -30, 24].getD t 0
def c41 : ℕ → ℤ := fun t => [40, -32, -34, 32, 22, 34, 4, -4, -22].getD t 0
def d41 : ℕ → ℤ := fun t => [14, -16, 2, 28, 38, -38, -2, 16, -28].getD t 0
def k41_0 : ℕ → ℤ := fun r => [-10, 20, 40, 14].getD r 0
def k41_1 : ℕ → ℤ := fun r => [-20, -10, 14, -40].getD r 0
def k41_2 : ℕ → ℤ := fun r => [-40, -14, -10, 20].getD r 0
def k41_3 : ℕ → ℤ := fun r => [-14, 40, -20, -10].getD r 0

theorem fc41_eq_gs : fc41 = gs 9 4 1 a41 b41 c41 d41 k41_0 k41_1 k41_2 k41_3 := by decide +kernel

theorem olh_41_36_prop5 : IsOLH 41 36 fc41 := by
  rw [fc41_eq_gs]
  apply prop5 9 4 1 a41 b41 c41 d41 k41_0 k41_1 k41_2 k41_3 2296
  all_goals decide +kernel

#print axioms olh_41_36_prop5

/-- 43 runs: the four sequences and the four columns of the border. -/
def a43 : ℕ → ℤ := fun t => [6, 4, -34, 0, 8, 34, -30, 30, -4].getD t 0
def b43 : ℕ → ℤ := fun t => [16, -20, 20, -36, -12, 36, 10, -10, 12].getD t 0
def c43 : ℕ → ℤ := fun t => [26, -14, 14, -28, -24, 28, 24, -2, 2].getD t 0
def d43 : ℕ → ℤ := fun t => [32, 42, -40, -38, -22, 40, -42, 22, 38].getD t 0
def k43_0 : ℕ → ℤ := fun r => [-6, -8, 16, 26, 32, 18, -18].getD r 0
def k43_1 : ℕ → ℤ := fun r => [-6, -8, 18, -26, -18, 32, -16].getD r 0
def k43_2 : ℕ → ℤ := fun r => [-8, -6, 16, -26, 18, -32, -18].getD r 0
def k43_3 : ℕ → ℤ := fun r => [-8, -6, 18, 26, -32, -18, -16].getD r 0

theorem fc43_eq_gs : fc43 = gs 9 7 0 a43 b43 c43 d43 k43_0 k43_1 k43_2 k43_3 := by decide +kernel

theorem olh_43_36_prop5 : IsOLH 43 36 fc43 := by
  rw [fc43_eq_gs]
  apply prop5 9 7 0 a43 b43 c43 d43 k43_0 k43_1 k43_2 k43_3 2704
  all_goals decide +kernel

#print axioms olh_43_36_prop5

/-- 44 runs: the four sequences and the four columns of the border. -/
def a44 : ℕ → ℤ := fun t => [-25, -21, 9, 33, 17, 21, -17, -33, 1].getD t 0
def b44 : ℕ → ℤ := fun t => [31, 5, 35, -5, -43, -35, 37, 43, -37].getD t 0
def c44 : ℕ → ℤ := fun t => [19, -27, -7, 7, -39, 15, 27, 39, -15].getD t 0
def d44 : ℕ → ℤ := fun t => [29, -13, 23, 13, 11, -41, 41, -23, -11].getD t 0
def k44_0 : ℕ → ℤ := fun r => [19, 25, 29, 31, -1, -9, 3, -3].getD r 0
def k44_1 : ℕ → ℤ := fun r => [25, -19, -31, 29, 3, -3, -9, -1].getD r 0
def k44_2 : ℕ → ℤ := fun r => [31, -29, 25, -19, -3, 3, -1, -9].getD r 0
def k44_3 : ℕ → ℤ := fun r => [-29, -31, 19, 25, -9, -1, -3, 3].getD r 0

theorem fc44_eq_gs : fc44 = gs 9 8 0 a44 b44 c44 d44 k44_0 k44_1 k44_2 k44_3 := by decide +kernel

theorem olh_44_36_prop5 : IsOLH 44 36 fc44 := by
  rw [fc44_eq_gs]
  apply prop5 9 8 0 a44 b44 c44 d44 k44_0 k44_1 k44_2 k44_3 2888
  all_goals decide +kernel

#print axioms olh_44_36_prop5

/-- 45 runs: the four sequences and the four columns of the border. -/
def a45 : ℕ → ℤ := fun t => [20, 24, -24, -22, -32, 22, 18, 2, 32].getD t 0
def b45 : ℕ → ℤ := fun t => [34, 4, -36, -4, -44, 38, 44, 36, -38].getD t 0
def c45 : ℕ → ℤ := fun t => [10, 40, 16, -28, 8, -16, 28, -40, -8].getD t 0
def d45 : ℕ → ℤ := fun t => [30, 14, -14, -12, 12, -26, 26, 42, -42].getD t 0
def k45_0 : ℕ → ℤ := fun r => [-20, 10, 30, 34, -2, -18, 6, -6].getD r 0
def k45_1 : ℕ → ℤ := fun r => [-34, 30, -10, -20, 6, -6, -18, -2].getD r 0
def k45_2 : ℕ → ℤ := fun r => [-10, -20, 34, -30, -6, 6, -2, -18].getD r 0
def k45_3 : ℕ → ℤ := fun r => [-30, -34, -20, 10, -18, -2, -6, 6].getD r 0

theorem fc45_eq_gs : fc45 = gs 9 8 1 a45 b45 c45 d45 k45_0 k45_1 k45_2 k45_3 := by decide +kernel

theorem olh_45_36_prop5 : IsOLH 45 36 fc45 := by
  rw [fc45_eq_gs]
  apply prop5 9 8 1 a45 b45 c45 d45 k45_0 k45_1 k45_2 k45_3 2956
  all_goals decide +kernel

#print axioms olh_45_36_prop5

/-- 47 runs: the four sequences and the four columns of the border. -/
def a47 : ℕ → ℤ := fun t => [36, -42, 42, 6, 46, -46, -10, 0, -6, 10].getD t 0
def b47 : ℕ → ℤ := fun t => [8, 32, -28, -4, 4, -20, 28, 30, -30, -16].getD t 0
def c47 : ℕ → ℤ := fun t => [18, 24, 34, 44, -44, -22, -18, -34, 22, -24].getD t 0
def d47 : ℕ → ℤ := fun t => [26, -26, -40, 2, 14, -14, -38, 38, 40, -2].getD t 0
def k47_0 : ℕ → ℤ := fun r => [-36, 8, -16, -20, 32, 12, -12].getD r 0
def k47_1 : ℕ → ℤ := fun r => [-8, -32, -12, 12, 20, -36, 16].getD r 0
def k47_2 : ℕ → ℤ := fun r => [-36, 8, 32, 12, -16, -20, -12].getD r 0
def k47_3 : ℕ → ℤ := fun r => [-8, -32, 20, -36, -12, 12, 16].getD r 0

theorem fc47_eq_gs : fc47 = gs 10 7 0 a47 b47 c47 d47 k47_0 k47_1 k47_2 k47_3 := by decide +kernel

theorem olh_47_40_prop5 : IsOLH 47 40 fc47 := by
  rw [fc47_eq_gs]
  apply prop5 10 7 0 a47 b47 c47 d47 k47_0 k47_1 k47_2 k47_3 3328
  all_goals decide +kernel

#print axioms olh_47_40_prop5

/-- 48 runs: the four sequences and the four columns of the border. -/
def a48 : ℕ → ℤ := fun t => [-7, -27, 33, 27, -33, -23, -21, 1, 23, -1].getD t 0
def b48 : ℕ → ℤ := fun t => [5, -35, 19, -41, -47, -11, 35, 47, 11, 41].getD t 0
def c48 : ℕ → ℤ := fun t => [-39, 31, 9, -31, -9, -13, -43, 37, -37, 43].getD t 0
def d48 : ℕ → ℤ := fun t => [-25, -17, -3, -15, 17, 29, -29, -45, 45, 15].getD t 0
def k48_0 : ℕ → ℤ := fun r => [-39, -25, 5, 7, -13, -3, 19, 21].getD r 0
def k48_1 : ℕ → ℤ := fun r => [-25, 39, 7, -5, -3, 13, 21, -19].getD r 0
def k48_2 : ℕ → ℤ := fun r => [7, 5, 25, 39, 21, 19, 3, 13].getD r 0
def k48_3 : ℕ → ℤ := fun r => [-5, 7, -39, 25, -19, 21, -13, 3].getD r 0

theorem fc48_eq_gs : fc48 = gs 10 8 0 a48 b48 c48 d48 k48_0 k48_1 k48_2 k48_3 := by decide +kernel

theorem olh_48_40_prop5 : IsOLH 48 40 fc48 := by
  rw [fc48_eq_gs]
  apply prop5 10 8 0 a48 b48 c48 d48 k48_0 k48_1 k48_2 k48_3 3200
  all_goals decide +kernel

#print axioms olh_48_40_prop5

/-- 49 runs: the four sequences and the four columns of the border. -/
def a49 : ℕ → ℤ := fun t => [10, 34, -26, -34, -2, -24, 26, 24, 2, -14].getD t 0
def b49 : ℕ → ℤ := fun t => [-44, -40, -6, -36, 6, 36, 40, 28, -48, 48].getD t 0
def c49 : ℕ → ℤ := fun t => [12, -38, 32, 42, 4, -42, -4, -32, 38, -20].getD t 0
def d49 : ℕ → ℤ := fun t => [16, -30, 18, 22, -22, -46, -8, 46, -18, 30].getD t 0
def k49_0 : ℕ → ℤ := fun r => [-44, -10, 12, 16, -20, -8, 14, 28].getD r 0
def k49_1 : ℕ → ℤ := fun r => [-10, 44, 16, -12, -8, 20, -28, 14].getD r 0
def k49_2 : ℕ → ℤ := fun r => [-16, -12, -10, -44, 14, 28, 20, 8].getD r 0
def k49_3 : ℕ → ℤ := fun r => [12, -16, 44, -10, -28, 14, 8, -20].getD r 0

theorem fc49_eq_gs : fc49 = gs 10 8 1 a49 b49 c49 d49 k49_0 k49_1 k49_2 k49_3 := by decide +kernel

theorem olh_49_40_prop5 : IsOLH 49 40 fc49 := by
  rw [fc49_eq_gs]
  apply prop5 10 8 1 a49 b49 c49 d49 k49_0 k49_1 k49_2 k49_3 3880
  all_goals decide +kernel

#print axioms olh_49_40_prop5

/-- 51 runs: the four sequences and the four columns of the border. -/
def a51 : ℕ → ℤ := fun t => [20, 34, 30, -28, -42, 50, 42, -50, 28, 0, -34].getD t 0
def b51 : ℕ → ℤ := fun t => [4, -2, 8, 32, -46, -32, -12, 12, 46, 2, -8].getD t 0
def c51 : ℕ → ℤ := fun t => [22, -18, 24, -14, 14, -16, 18, -48, 48, -24, 16].getD t 0
def d51 : ℕ → ℤ := fun t => [40, 26, 36, -44, 6, -26, -6, -36, -38, 38, 44].getD t 0
def k51_0 : ℕ → ℤ := fun r => [-20, -30, 4, 22, 40, 10, -10].getD r 0
def k51_1 : ℕ → ℤ := fun r => [-30, -20, -4, -22, -10, 10, 40].getD r 0
def k51_2 : ℕ → ℤ := fun r => [-40, 10, -22, 4, -10, -30, -20].getD r 0
def k51_3 : ℕ → ℤ := fun r => [10, -40, 22, -4, -20, -30, -10].getD r 0

theorem fc51_eq_gs : fc51 = gs 11 7 0 a51 b51 c51 d51 k51_0 k51_1 k51_2 k51_3 := by decide +kernel

theorem olh_51_44_prop5 : IsOLH 51 44 fc51 := by
  rw [fc51_eq_gs]
  apply prop5 11 7 0 a51 b51 c51 d51 k51_0 k51_1 k51_2 k51_3 3600
  all_goals decide +kernel

#print axioms olh_51_44_prop5

/-- 52 runs: the four sequences and the four columns of the border. -/
def a52 : ℕ → ℤ := fun t => [25, -21, 39, -39, 49, 27, -11, 11, -49, 21, 47, -47].getD t 0
def b52 : ℕ → ℤ := fun t => [9, -33, -29, -3, -9, -1, 29, 17, 3, -17, 1, 33].getD t 0
def c52 : ℕ → ℤ := fun t => [15, -31, 41, -23, 31, 23, -41, -51, -13, -45, 13, 51].getD t 0
def d52 : ℕ → ℤ := fun t => [35, 37, -35, -37, -7, 5, -43, -5, 19, 7, -19, 43].getD t 0
def k52_0 : ℕ → ℤ := fun r => [-45, -27, -25, 15].getD r 0
def k52_1 : ℕ → ℤ := fun r => [-27, 45, -15, -25].getD r 0
def k52_2 : ℕ → ℤ := fun r => [-25, -15, 45, -27].getD r 0
def k52_3 : ℕ → ℤ := fun r => [15, -25, -27, -45].getD r 0

theorem fc52_eq_gs : fc52 = gs 12 4 0 a52 b52 c52 d52 k52_0 k52_1 k52_2 k52_3 := by decide +kernel

theorem olh_52_48_prop5 : IsOLH 52 48 fc52 := by
  rw [fc52_eq_gs]
  apply prop5 12 4 0 a52 b52 c52 d52 k52_0 k52_1 k52_2 k52_3 3604
  all_goals decide +kernel

#print axioms olh_52_48_prop5

/-- 53 runs: the four sequences and the four columns of the border. -/
def a53 : ℕ → ℤ := fun t => [-18, 16, -40, 2, 42, 40, -16, -42, 32, 24, -24].getD t 0
def b53 : ℕ → ℤ := fun t => [52, 22, 38, -38, 30, -10, 10, 34, -34, -22, -30].getD t 0
def c53 : ℕ → ℤ := fun t => [4, 28, 50, -12, 12, -46, -28, -50, 46, -14, 14].getD t 0
def d53 : ℕ → ℤ := fun t => [6, 44, 20, -20, 26, -48, -26, 36, -44, -36, 48].getD t 0
def k53_0 : ℕ → ℤ := fun r => [4, 6, 18, 52, -2, -32, 8, -8].getD r 0
def k53_1 : ℕ → ℤ := fun r => [6, -4, -52, 18, 8, -8, -32, -2].getD r 0
def k53_2 : ℕ → ℤ := fun r => [18, 52, -4, -6, -8, 8, -2, -32].getD r 0
def k53_3 : ℕ → ℤ := fun r => [-52, 18, -6, 4, -32, -2, -8, 8].getD r 0

theorem fc53_eq_gs : fc53 = gs 11 8 1 a53 b53 c53 d53 k53_0 k53_1 k53_2 k53_3 := by decide +kernel

theorem olh_53_44_prop5 : IsOLH 53 44 fc53 := by
  rw [fc53_eq_gs]
  apply prop5 11 8 1 a53 b53 c53 d53 k53_0 k53_1 k53_2 k53_3 4236
  all_goals decide +kernel

#print axioms olh_53_44_prop5

/-- 55 runs: the four sequences and the four columns of the border. -/
def a55 : ℕ → ℤ := fun t => [12, -32, 42, 52, -42, 0, 48, -48, -52, 32, 24, 36].getD t 0
def b55 : ℕ → ℤ := fun t => [6, 8, 10, -8, -2, 50, -10, -18, 34, -34, 2, -50].getD t 0
def c55 : ℕ → ℤ := fun t => [28, 14, -14, -54, 22, -22, 16, -20, -28, 20, -16, 54].getD t 0
def d55 : ℕ → ℤ := fun t => [44, -26, 4, -38, -44, -40, 38, 46, 40, -4, 26, -46].getD t 0
def k55_0 : ℕ → ℤ := fun r => [-12, -24, -36, 6, -18, 30, -30].getD r 0
def k55_1 : ℕ → ℤ := fun r => [-6, -24, 18, -30, 30, -12, -36].getD r 0
def k55_2 : ℕ → ℤ := fun r => [-12, -24, -36, -18, 6, -30, 30].getD r 0
def k55_3 : ℕ → ℤ := fun r => [-6, -24, 18, 30, -30, -36, -12].getD r 0

theorem fc55_eq_gs : fc55 = gs 12 7 0 a55 b55 c55 d55 k55_0 k55_1 k55_2 k55_3 := by decide +kernel

theorem olh_55_48_prop5 : IsOLH 55 48 fc55 := by
  rw [fc55_eq_gs]
  apply prop5 12 7 0 a55 b55 c55 d55 k55_0 k55_1 k55_2 k55_3 4176
  all_goals decide +kernel

#print axioms olh_55_48_prop5

/-- 56 runs: the four sequences and the four columns of the border. -/
def a56 : ℕ → ℤ := fun t => [29, 23, 41, -23, -19, 7, 19, -25, -7, 5, -5, -41, 25].getD t 0
def b56 : ℕ → ℤ := fun t => [51, -21, -13, -17, 13, 21, -45, 17, 11, 39, 45, -11, -39].getD t 0
def c56 : ℕ → ℤ := fun t => [27, 49, 43, -49, -9, -33, -53, -1, 1, 53, -43, 9, 33].getD t 0
def d56 : ℕ → ℤ := fun t => [3, -55, 37, -31, 55, 31, -35, 35, -15, -37, -47, 47, 15].getD t 0
def k56_0 : ℕ → ℤ := fun r => [-29, 3, 27, 51].getD r 0
def k56_1 : ℕ → ℤ := fun r => [-51, -27, 3, -29].getD r 0
def k56_2 : ℕ → ℤ := fun r => [-27, 51, -29, -3].getD r 0
def k56_3 : ℕ → ℤ := fun r => [-3, -29, -51, 27].getD r 0

theorem fc56_eq_gs : fc56 = gs 13 4 0 a56 b56 c56 d56 k56_0 k56_1 k56_2 k56_3 := by decide +kernel

theorem olh_56_52_prop5 : IsOLH 56 52 fc56 := by
  rw [fc56_eq_gs]
  apply prop5 13 4 0 a56 b56 c56 d56 k56_0 k56_1 k56_2 k56_3 4180
  all_goals decide +kernel

#print axioms olh_56_52_prop5

/-- 57 runs: the four sequences and the four columns of the border. -/
def a57 : ℕ → ℤ := fun t => [38, -20, -26, 26, 8, 24, -42, -24, 42, -8, 6, 20, -6].getD t 0
def b57 : ℕ → ℤ := fun t => [44, -14, 22, 40, 18, -18, -22, 48, -40, -48, -12, 14, 12].getD t 0
def c57 : ℕ → ℤ := fun t => [32, 4, 46, 30, -10, -4, 10, -52, -46, 52, -54, 54, -30].getD t 0
def d57 : ℕ → ℤ := fun t => [2, 28, 50, -56, -34, -50, -28, 34, 56, -16, -36, 16, 36].getD t 0
def k57_0 : ℕ → ℤ := fun r => [-38, 2, 32, 44].getD r 0
def k57_1 : ℕ → ℤ := fun r => [-44, -32, 2, -38].getD r 0
def k57_2 : ℕ → ℤ := fun r => [-32, 44, -38, -2].getD r 0
def k57_3 : ℕ → ℤ := fun r => [-2, -38, -44, 32].getD r 0

theorem fc57_eq_gs : fc57 = gs 13 4 1 a57 b57 c57 d57 k57_0 k57_1 k57_2 k57_3 := by decide +kernel

theorem olh_57_52_prop5 : IsOLH 57 52 fc57 := by
  rw [fc57_eq_gs]
  apply prop5 13 4 1 a57 b57 c57 d57 k57_0 k57_1 k57_2 k57_3 4408
  all_goals decide +kernel

#print axioms olh_57_52_prop5

/-- 59 runs: the four sequences and the four columns of the border. -/
def a59 : ℕ → ℤ := fun t => [52, 0, 12, 42, 58, 36, -48, -42, 48, -12, -36, -58].getD t 0
def b59 : ℕ → ℤ := fun t => [2, -38, -40, 54, -24, 28, 22, -54, -28, 38, -22, 24].getD t 0
def c59 : ℕ → ℤ := fun t => [8, 4, 56, 26, -30, 30, -32, 16, -56, 32, -26, -14].getD t 0
def d59 : ℕ → ℤ := fun t => [10, -20, -34, -46, 34, -44, 20, -18, -50, 44, 46, 50].getD t 0
def k59_0 : ℕ → ℤ := fun r => [-52, -40, 4, -18, 2, 8, -14, 16, 10, 6, -6].getD r 0
def k59_1 : ℕ → ℤ := fun r => [-4, -18, -52, 40, -16, -8, -2, -6, 14, 10, 6].getD r 0
def k59_2 : ℕ → ℤ := fun r => [18, -4, -40, -52, 6, -8, 2, -6, 14, -10, -16].getD r 0
def k59_3 : ℕ → ℤ := fun r => [40, -52, 18, 4, -10, 16, 8, -6, -2, 6, -14].getD r 0

theorem fc59_eq_gs : fc59 = gs 12 11 0 a59 b59 c59 d59 k59_0 k59_1 k59_2 k59_3 := by decide +kernel

theorem olh_59_48_prop5 : IsOLH 59 48 fc59 := by
  rw [fc59_eq_gs]
  apply prop5 12 11 0 a59 b59 c59 d59 k59_0 k59_1 k59_2 k59_3 5336
  all_goals decide +kernel

#print axioms olh_59_48_prop5

/-- 60 runs: the four sequences and the four columns of the border. -/
def a60 : ℕ → ℤ := fun t => [43, -33, 33, -37, 7, -47, -55, 37, 47, 9, -7, 55, 1].getD t 0
def b60 : ℕ → ℤ := fun t => [51, 23, 35, -23, -31, 29, 31, -15, 15, 21, -29, -35, -21].getD t 0
def c60 : ℕ → ℤ := fun t => [13, 5, -59, 53, 27, -49, 49, 45, -5, 59, -53, -27, -45].getD t 0
def d60 : ℕ → ℤ := fun t => [19, 25, -17, 57, -39, -11, -57, -41, 39, 41, 11, -25, 17].getD t 0
def k60_0 : ℕ → ℤ := fun r => [-43, 13, 19, 51, -1, -9, 3, -3].getD r 0
def k60_1 : ℕ → ℤ := fun r => [-51, 19, -13, -43, 3, -3, -9, -1].getD r 0
def k60_2 : ℕ → ℤ := fun r => [-13, -43, 51, -19, -3, 3, -1, -9].getD r 0
def k60_3 : ℕ → ℤ := fun r => [-19, -51, -43, 13, -9, -1, -3, 3].getD r 0

theorem fc60_eq_gs : fc60 = gs 13 8 0 a60 b60 c60 d60 k60_0 k60_1 k60_2 k60_3 := by decide +kernel

theorem olh_60_52_prop5 : IsOLH 60 52 fc60 := by
  rw [fc60_eq_gs]
  apply prop5 13 8 0 a60 b60 c60 d60 k60_0 k60_1 k60_2 k60_3 5080
  all_goals decide +kernel

#print axioms olh_60_52_prop5

/-- 61 runs: the four sequences and the four columns of the border. -/
def a61 : ℕ → ℤ := fun t => [-20, 32, -40, -6, -50, -34, 2, 50, 6, 40, 56, 34, -56].getD t 0
def b61 : ℕ → ℤ := fun t => [48, -36, 18, 36, -28, -12, -22, 30, 12, 22, -18, -30, 28].getD t 0
def c61 : ℕ → ℤ := fun t => [14, -4, 26, -46, -60, 60, -54, 52, -26, -52, 4, 46, 54].getD t 0
def d61 : ℕ → ℤ := fun t => [38, 16, -42, -58, 24, 10, -16, -10, 44, -44, 42, -24, 58].getD t 0
def k61_0 : ℕ → ℤ := fun r => [14, 20, 38, 48, -2, -32, 8, -8].getD r 0
def k61_1 : ℕ → ℤ := fun r => [20, -14, -48, 38, 8, -8, -32, -2].getD r 0
def k61_2 : ℕ → ℤ := fun r => [48, -38, 20, -14, -8, 8, -2, -32].getD r 0
def k61_3 : ℕ → ℤ := fun r => [-38, -48, 14, 20, -32, -2, -8, 8].getD r 0

theorem fc61_eq_gs : fc61 = gs 13 8 1 a61 b61 c61 d61 k61_0 k61_1 k61_2 k61_3 := by decide +kernel

theorem olh_61_52_prop5 : IsOLH 61 52 fc61 := by
  rw [fc61_eq_gs]
  apply prop5 13 8 1 a61 b61 c61 d61 k61_0 k61_1 k61_2 k61_3 5500
  all_goals decide +kernel

#print axioms olh_61_52_prop5

end OLHCirc
