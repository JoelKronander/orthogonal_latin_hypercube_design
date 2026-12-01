import Designs.FourCirculant.Run17
import Designs.FourCirculant.Run20
import Designs.FourCirculant.Run21
import Designs.FourCirculant.Run31
import Designs.FourCirculant.Run32
import Designs.FourCirculant.Run33
import Designs.FourCirculant.Run35
import Designs.FourCirculant.Run36
import Designs.FourCirculant.Run37
import Designs.FourCirculant.Run39
import Designs.FourCirculant.Run40
import Designs.FourCirculant.Run41
import Designs.FourCirculant.Run43
import Designs.FourCirculant.Run44
import Designs.FourCirculant.Run45
import Designs.FourCirculant.Run47
import Designs.FourCirculant.Run48
import Designs.FourCirculant.Run49
import Designs.FourCirculant.Run51
import Designs.FourCirculant.Run52
import Designs.FourCirculant.Run53
import Designs.FourCirculant.Run55
import Designs.FourCirculant.Run56
import Designs.FourCirculant.Run57
import Designs.FourCirculant.Run59
import Designs.FourCirculant.Run60
import Designs.FourCirculant.Run61
import Theorem2.Proposition2

/-!
# The designs of Proposition 2

Written by `programs/four_circulant/gen_examples2.py`.  For each of the 27 designs: its four
sequences and the four columns of its border (in the integer scaling); the design equals
`gs q f z a b c d k0 k1 k2 k3`; and conditions (i), (ii), (iii) of Proposition 2 hold, so
`four_circulant` says that it is an orthogonal Latin hypercube.
-/

set_option maxRecDepth 100000

namespace OLHCirc

open OLH

/-- 17 runs: the four sequences and the four columns of the border. -/
def sa17 : ℕ → ℤ := fun t => [2, -4, 4].getD t 0
def sb17 : ℕ → ℤ := fun t => [12, -10, 10].getD t 0
def sc17 : ℕ → ℤ := fun t => [8, -16, 16].getD t 0
def sd17 : ℕ → ℤ := fun t => [14, -6, 6].getD t 0
def k17_0 : ℕ → ℤ := fun r => [-2, 12, 8, 14].getD r 0
def k17_1 : ℕ → ℤ := fun r => [-12, -2, 14, -8].getD r 0
def k17_2 : ℕ → ℤ := fun r => [-8, -14, -2, 12].getD r 0
def k17_3 : ℕ → ℤ := fun r => [-14, 8, -12, -2].getD r 0

theorem fc17_eq_gs : fc17 = gs 3 4 1 sa17 sb17 sc17 sd17 k17_0 k17_1 k17_2 k17_3 := by decide +kernel

theorem olh_17_12_four_circulant : IsOLH 17 12 fc17 := by
  rw [fc17_eq_gs]
  apply four_circulant 3 4 1 sa17 sb17 sc17 sd17 k17_0 k17_1 k17_2 k17_3 408
  all_goals decide +kernel

/-- 20 runs: the four sequences and the four columns of the border. -/
def sa20 : ℕ → ℤ := fun t => [5, 1, 9].getD t 0
def sb20 : ℕ → ℤ := fun t => [15, 17, -17].getD t 0
def sc20 : ℕ → ℤ := fun t => [11, 19, -19].getD t 0
def sd20 : ℕ → ℤ := fun t => [13, 7, -7].getD t 0
def k20_0 : ℕ → ℤ := fun r => [-5, 11, 13, 15, -1, -9, 3, -3].getD r 0
def k20_1 : ℕ → ℤ := fun r => [-15, 13, -11, -5, 3, -3, -9, -1].getD r 0
def k20_2 : ℕ → ℤ := fun r => [-11, -5, 15, -13, -3, 3, -1, -9].getD r 0
def k20_3 : ℕ → ℤ := fun r => [-13, -15, -5, 11, -9, -1, -3, 3].getD r 0

theorem fc20_eq_gs : fc20 = gs 3 8 0 sa20 sb20 sc20 sd20 k20_0 k20_1 k20_2 k20_3 := by decide +kernel

theorem olh_20_12_four_circulant : IsOLH 20 12 fc20 := by
  rw [fc20_eq_gs]
  apply four_circulant 3 8 0 sa20 sb20 sc20 sd20 k20_0 k20_1 k20_2 k20_3 640
  all_goals decide +kernel

/-- 21 runs: the four sequences and the four columns of the border. -/
def sa21 : ℕ → ℤ := fun t => [-6, 2, 8].getD t 0
def sb21 : ℕ → ℤ := fun t => [18, 16, -16].getD t 0
def sc21 : ℕ → ℤ := fun t => [12, 20, -20].getD t 0
def sd21 : ℕ → ℤ := fun t => [14, 10, -10].getD t 0
def k21_0 : ℕ → ℤ := fun r => [6, 12, 14, 18, -2, -8, 4, -4].getD r 0
def k21_1 : ℕ → ℤ := fun r => [-18, 14, -12, 6, 4, -4, -8, -2].getD r 0
def k21_2 : ℕ → ℤ := fun r => [-12, 6, 18, -14, -4, 4, -2, -8].getD r 0
def k21_3 : ℕ → ℤ := fun r => [-14, -18, 6, 12, -8, -2, -4, 4].getD r 0

theorem fc21_eq_gs : fc21 = gs 3 8 1 sa21 sb21 sc21 sd21 k21_0 k21_1 k21_2 k21_3 := by decide +kernel

theorem olh_21_12_four_circulant : IsOLH 21 12 fc21 := by
  rw [fc21_eq_gs]
  apply four_circulant 3 8 1 sa21 sb21 sc21 sd21 k21_0 k21_1 k21_2 k21_3 800
  all_goals decide +kernel

/-- 31 runs: the four sequences and the four columns of the border. -/
def sa31 : ℕ → ℤ := fun t => [4, -22, 20, -8, 22, 0].getD t 0
def sb31 : ℕ → ℤ := fun t => [16, 30, -14, 14, -24, -30].getD t 0
def sc31 : ℕ → ℤ := fun t => [18, -18, -10, 10, -2, 2].getD t 0
def sd31 : ℕ → ℤ := fun t => [26, -26, -28, 6, 28, -6].getD t 0
def k31_0 : ℕ → ℤ := fun r => [-4, 8, -20, 16, -24, 12, -12].getD r 0
def k31_1 : ℕ → ℤ := fun r => [-12, -4, 8, 24, 12, -16, -20].getD r 0
def k31_2 : ℕ → ℤ := fun r => [-12, 8, 16, -20, -4, 12, -24].getD r 0
def k31_3 : ℕ → ℤ := fun r => [24, -16, -12, -4, 12, 8, -20].getD r 0

theorem fc31_eq_gs : fc31 = gs 6 7 0 sa31 sb31 sc31 sd31 k31_0 k31_1 k31_2 k31_3 := by decide +kernel

theorem olh_31_24_four_circulant : IsOLH 31 24 fc31 := by
  rw [fc31_eq_gs]
  apply four_circulant 6 7 0 sa31 sb31 sc31 sd31 k31_0 k31_1 k31_2 k31_3 1600
  all_goals decide +kernel

/-- 32 runs: the four sequences and the four columns of the border. -/
def sa32 : ℕ → ℤ := fun t => [5, 25, 1, -1, -25, -29, 29].getD t 0
def sb32 : ℕ → ℤ := fun t => [21, -23, -19, 17, 19, 23, -17].getD t 0
def sc32 : ℕ → ℤ := fun t => [13, -11, 11, 9, -9, -31, 31].getD t 0
def sd32 : ℕ → ℤ := fun t => [27, 3, -7, 7, -3, 15, -15].getD t 0
def k32_0 : ℕ → ℤ := fun r => [-5, 21, 13, 27].getD r 0
def k32_1 : ℕ → ℤ := fun r => [-21, -5, 27, -13].getD r 0
def k32_2 : ℕ → ℤ := fun r => [-13, -27, -5, 21].getD r 0
def k32_3 : ℕ → ℤ := fun r => [-27, 13, -21, -5].getD r 0

theorem fc32_eq_gs : fc32 = gs 7 4 0 sa32 sb32 sc32 sd32 k32_0 k32_1 k32_2 k32_3 := by decide +kernel

theorem olh_32_28_four_circulant : IsOLH 32 28 fc32 := by
  rw [fc32_eq_gs]
  apply four_circulant 7 4 0 sa32 sb32 sc32 sd32 k32_0 k32_1 k32_2 k32_3 1364
  all_goals decide +kernel

/-- 33 runs: the four sequences and the four columns of the border. -/
def sa33 : ℕ → ℤ := fun t => [2, -28, 14, -26, -14, 28, 26].getD t 0
def sb33 : ℕ → ℤ := fun t => [24, 16, -18, -16, 20, -20, 18].getD t 0
def sc33 : ℕ → ℤ := fun t => [4, 32, -12, -8, -32, 8, 12].getD t 0
def sd33 : ℕ → ℤ := fun t => [30, -6, 6, -10, 22, 10, -22].getD t 0
def k33_0 : ℕ → ℤ := fun r => [-2, 24, 4, 30].getD r 0
def k33_1 : ℕ → ℤ := fun r => [-24, -2, 30, -4].getD r 0
def k33_2 : ℕ → ℤ := fun r => [-4, -30, -2, 24].getD r 0
def k33_3 : ℕ → ℤ := fun r => [-30, 4, -24, -2].getD r 0

theorem fc33_eq_gs : fc33 = gs 7 4 1 sa33 sb33 sc33 sd33 k33_0 k33_1 k33_2 k33_3 := by decide +kernel

theorem olh_33_28_four_circulant : IsOLH 33 28 fc33 := by
  rw [fc33_eq_gs]
  apply four_circulant 7 4 1 sa33 sb33 sc33 sd33 k33_0 k33_1 k33_2 k33_3 1496
  all_goals decide +kernel

/-- 35 runs: the four sequences and the four columns of the border. -/
def sa35 : ℕ → ℤ := fun t => [2, 0, 32, -32, -30, -10, 30].getD t 0
def sb35 : ℕ → ℤ := fun t => [12, 22, -26, 24, -22, -6, 6].getD t 0
def sc35 : ℕ → ℤ := fun t => [14, 18, -8, 8, 20, -20, -18].getD t 0
def sd35 : ℕ → ℤ := fun t => [-16, 28, -28, -34, -4, 4, 34].getD t 0
def k35_0 : ℕ → ℤ := fun r => [-2, 10, 12, 24, -26, 14, -16].getD r 0
def k35_1 : ℕ → ℤ := fun r => [10, 26, -16, -24, -14, -2, -12].getD r 0
def k35_2 : ℕ → ℤ := fun r => [16, -2, -14, 12, 24, 10, -26].getD r 0
def k35_3 : ℕ → ℤ := fun r => [-24, 14, 10, -12, 16, 26, -2].getD r 0

theorem fc35_eq_gs : fc35 = gs 7 7 0 sa35 sb35 sc35 sd35 k35_0 k35_1 k35_2 k35_3 := by decide +kernel

theorem olh_35_28_four_circulant : IsOLH 35 28 fc35 := by
  rw [fc35_eq_gs]
  apply four_circulant 7 7 0 sa35 sb35 sc35 sd35 k35_0 k35_1 k35_2 k35_3 1952
  all_goals decide +kernel

/-- 36 runs: the four sequences and the four columns of the border. -/
def sa36 : ℕ → ℤ := fun t => [-23, -19, -13, 9, 13, 19, 1].getD t 0
def sb36 : ℕ → ℤ := fun t => [35, 33, -33, 25, -25, -29, 29].getD t 0
def sc36 : ℕ → ℤ := fun t => [5, -21, 31, 21, -31, -7, 7].getD t 0
def sd36 : ℕ → ℤ := fun t => [11, 17, -15, 27, -17, 15, -27].getD t 0
def k36_0 : ℕ → ℤ := fun r => [5, 11, 23, 35, -1, -9, 3, -3].getD r 0
def k36_1 : ℕ → ℤ := fun r => [11, -5, -35, 23, 3, -3, -9, -1].getD r 0
def k36_2 : ℕ → ℤ := fun r => [23, 35, -5, -11, -3, 3, -1, -9].getD r 0
def k36_3 : ℕ → ℤ := fun r => [-35, 23, -11, 5, -9, -1, -3, 3].getD r 0

theorem fc36_eq_gs : fc36 = gs 7 8 0 sa36 sb36 sc36 sd36 k36_0 k36_1 k36_2 k36_3 := by decide +kernel

theorem olh_36_28_four_circulant : IsOLH 36 28 fc36 := by
  rw [fc36_eq_gs]
  apply four_circulant 7 8 0 sa36 sb36 sc36 sd36 k36_0 k36_1 k36_2 k36_3 2000
  all_goals decide +kernel

/-- 37 runs: the four sequences and the four columns of the border. -/
def sa37 : ℕ → ℤ := fun t => [-30, -20, -10, 10, 2, 20, 8].getD t 0
def sb37 : ℕ → ℤ := fun t => [28, -24, 32, 36, 24, -36, -32].getD t 0
def sc37 : ℕ → ℤ := fun t => [12, 6, -22, -6, 22, 34, -34].getD t 0
def sd37 : ℕ → ℤ := fun t => [16, 18, -14, 14, -26, 26, -18].getD t 0
def k37_0 : ℕ → ℤ := fun r => [12, 16, 28, 30, -2, -8, 4, -4].getD r 0
def k37_1 : ℕ → ℤ := fun r => [16, -12, 30, -28, 4, -4, -8, -2].getD r 0
def k37_2 : ℕ → ℤ := fun r => [30, 28, -16, -12, -4, 4, -2, -8].getD r 0
def k37_3 : ℕ → ℤ := fun r => [-28, 30, 12, -16, -8, -2, -4, 4].getD r 0

theorem fc37_eq_gs : fc37 = gs 7 8 1 sa37 sb37 sc37 sd37 k37_0 k37_1 k37_2 k37_3 := by decide +kernel

theorem olh_37_28_four_circulant : IsOLH 37 28 fc37 := by
  rw [fc37_eq_gs]
  apply four_circulant 7 8 1 sa37 sb37 sc37 sd37 k37_0 k37_1 k37_2 k37_3 2184
  all_goals decide +kernel

/-- 39 runs: the four sequences and the four columns of the border. -/
def sa39 : ℕ → ℤ := fun t => [28, 0, -32, -6, 34, 6, 32, -34].getD t 0
def sb39 : ℕ → ℤ := fun t => [4, -36, -8, -18, -10, 36, 18, 10].getD t 0
def sc39 : ℕ → ℤ := fun t => [20, -30, 24, 30, -14, -26, 26, 14].getD t 0
def sd39 : ℕ → ℤ := fun t => [16, -22, 22, 38, -2, -16, 2, -38].getD t 0
def k39_0 : ℕ → ℤ := fun r => [-28, 4, -8, 20, 24, 12, -12].getD r 0
def k39_1 : ℕ → ℤ := fun r => [-24, -20, 8, 12, -28, -12, -4].getD r 0
def k39_2 : ℕ → ℤ := fun r => [-12, -8, -24, -20, 12, -28, 4].getD r 0
def k39_3 : ℕ → ℤ := fun r => [-4, -28, 24, -12, 20, 8, 12].getD r 0

theorem fc39_eq_gs : fc39 = gs 8 7 0 sa39 sb39 sc39 sd39 k39_0 k39_1 k39_2 k39_3 := by decide +kernel

theorem olh_39_32_four_circulant : IsOLH 39 32 fc39 := by
  rw [fc39_eq_gs]
  apply four_circulant 8 7 0 sa39 sb39 sc39 sd39 k39_0 k39_1 k39_2 k39_3 2128
  all_goals decide +kernel

/-- 40 runs: the four sequences and the four columns of the border. -/
def sa40 : ℕ → ℤ := fun t => [27, 13, -29, 29, -13, -9, -21, 9, 21].getD t 0
def sb40 : ℕ → ℤ := fun t => [37, 15, 1, 35, 23, -35, -1, -15, -23].getD t 0
def sc40 : ℕ → ℤ := fun t => [5, -11, 17, -7, 25, 7, -25, 11, -17].getD t 0
def sd40 : ℕ → ℤ := fun t => [3, 31, -31, 19, 33, -39, -33, -19, 39].getD t 0
def k40_0 : ℕ → ℤ := fun r => [-27, 3, 5, 37].getD r 0
def k40_1 : ℕ → ℤ := fun r => [-37, -5, 3, -27].getD r 0
def k40_2 : ℕ → ℤ := fun r => [-5, 37, -27, -3].getD r 0
def k40_3 : ℕ → ℤ := fun r => [-3, -27, -37, 5].getD r 0

theorem fc40_eq_gs : fc40 = gs 9 4 0 sa40 sb40 sc40 sd40 k40_0 k40_1 k40_2 k40_3 := by decide +kernel

theorem olh_40_36_four_circulant : IsOLH 40 36 fc40 := by
  rw [fc40_eq_gs]
  apply four_circulant 9 4 0 sa40 sb40 sc40 sd40 k40_0 k40_1 k40_2 k40_3 2132
  all_goals decide +kernel

/-- 41 runs: the four sequences and the four columns of the border. -/
def sa41 : ℕ → ℤ := fun t => [10, -18, 8, -6, 6, -8, 18, -12, 12].getD t 0
def sb41 : ℕ → ℤ := fun t => [20, 36, 26, -36, -26, -24, 30, -30, 24].getD t 0
def sc41 : ℕ → ℤ := fun t => [40, -32, -34, 32, 22, 34, 4, -4, -22].getD t 0
def sd41 : ℕ → ℤ := fun t => [14, -16, 2, 28, 38, -38, -2, 16, -28].getD t 0
def k41_0 : ℕ → ℤ := fun r => [-10, 20, 40, 14].getD r 0
def k41_1 : ℕ → ℤ := fun r => [-20, -10, 14, -40].getD r 0
def k41_2 : ℕ → ℤ := fun r => [-40, -14, -10, 20].getD r 0
def k41_3 : ℕ → ℤ := fun r => [-14, 40, -20, -10].getD r 0

theorem fc41_eq_gs : fc41 = gs 9 4 1 sa41 sb41 sc41 sd41 k41_0 k41_1 k41_2 k41_3 := by decide +kernel

theorem olh_41_36_four_circulant : IsOLH 41 36 fc41 := by
  rw [fc41_eq_gs]
  apply four_circulant 9 4 1 sa41 sb41 sc41 sd41 k41_0 k41_1 k41_2 k41_3 2296
  all_goals decide +kernel

/-- 43 runs: the four sequences and the four columns of the border. -/
def sa43 : ℕ → ℤ := fun t => [6, 4, -34, 0, 8, 34, -30, 30, -4].getD t 0
def sb43 : ℕ → ℤ := fun t => [16, -20, 20, -36, -12, 36, 10, -10, 12].getD t 0
def sc43 : ℕ → ℤ := fun t => [26, -14, 14, -28, -24, 28, 24, -2, 2].getD t 0
def sd43 : ℕ → ℤ := fun t => [32, 42, -40, -38, -22, 40, -42, 22, 38].getD t 0
def k43_0 : ℕ → ℤ := fun r => [-6, -8, 16, 26, 32, 18, -18].getD r 0
def k43_1 : ℕ → ℤ := fun r => [-6, -8, 18, -26, -18, 32, -16].getD r 0
def k43_2 : ℕ → ℤ := fun r => [-8, -6, 16, -26, 18, -32, -18].getD r 0
def k43_3 : ℕ → ℤ := fun r => [-8, -6, 18, 26, -32, -18, -16].getD r 0

theorem fc43_eq_gs : fc43 = gs 9 7 0 sa43 sb43 sc43 sd43 k43_0 k43_1 k43_2 k43_3 := by decide +kernel

theorem olh_43_36_four_circulant : IsOLH 43 36 fc43 := by
  rw [fc43_eq_gs]
  apply four_circulant 9 7 0 sa43 sb43 sc43 sd43 k43_0 k43_1 k43_2 k43_3 2704
  all_goals decide +kernel

/-- 44 runs: the four sequences and the four columns of the border. -/
def sa44 : ℕ → ℤ := fun t => [-25, -21, 9, 33, 17, 21, -17, -33, 1].getD t 0
def sb44 : ℕ → ℤ := fun t => [31, 5, 35, -5, -43, -35, 37, 43, -37].getD t 0
def sc44 : ℕ → ℤ := fun t => [19, -27, -7, 7, -39, 15, 27, 39, -15].getD t 0
def sd44 : ℕ → ℤ := fun t => [29, -13, 23, 13, 11, -41, 41, -23, -11].getD t 0
def k44_0 : ℕ → ℤ := fun r => [19, 25, 29, 31, -1, -9, 3, -3].getD r 0
def k44_1 : ℕ → ℤ := fun r => [25, -19, -31, 29, 3, -3, -9, -1].getD r 0
def k44_2 : ℕ → ℤ := fun r => [31, -29, 25, -19, -3, 3, -1, -9].getD r 0
def k44_3 : ℕ → ℤ := fun r => [-29, -31, 19, 25, -9, -1, -3, 3].getD r 0

theorem fc44_eq_gs : fc44 = gs 9 8 0 sa44 sb44 sc44 sd44 k44_0 k44_1 k44_2 k44_3 := by decide +kernel

theorem olh_44_36_four_circulant : IsOLH 44 36 fc44 := by
  rw [fc44_eq_gs]
  apply four_circulant 9 8 0 sa44 sb44 sc44 sd44 k44_0 k44_1 k44_2 k44_3 2888
  all_goals decide +kernel

/-- 45 runs: the four sequences and the four columns of the border. -/
def sa45 : ℕ → ℤ := fun t => [20, 24, -24, -22, -32, 22, 18, 2, 32].getD t 0
def sb45 : ℕ → ℤ := fun t => [34, 4, -36, -4, -44, 38, 44, 36, -38].getD t 0
def sc45 : ℕ → ℤ := fun t => [10, 40, 16, -28, 8, -16, 28, -40, -8].getD t 0
def sd45 : ℕ → ℤ := fun t => [30, 14, -14, -12, 12, -26, 26, 42, -42].getD t 0
def k45_0 : ℕ → ℤ := fun r => [-20, 10, 30, 34, -2, -18, 6, -6].getD r 0
def k45_1 : ℕ → ℤ := fun r => [-34, 30, -10, -20, 6, -6, -18, -2].getD r 0
def k45_2 : ℕ → ℤ := fun r => [-10, -20, 34, -30, -6, 6, -2, -18].getD r 0
def k45_3 : ℕ → ℤ := fun r => [-30, -34, -20, 10, -18, -2, -6, 6].getD r 0

theorem fc45_eq_gs : fc45 = gs 9 8 1 sa45 sb45 sc45 sd45 k45_0 k45_1 k45_2 k45_3 := by decide +kernel

theorem olh_45_36_four_circulant : IsOLH 45 36 fc45 := by
  rw [fc45_eq_gs]
  apply four_circulant 9 8 1 sa45 sb45 sc45 sd45 k45_0 k45_1 k45_2 k45_3 2956
  all_goals decide +kernel

/-- 47 runs: the four sequences and the four columns of the border. -/
def sa47 : ℕ → ℤ := fun t => [36, -42, 42, 6, 46, -46, -10, 0, -6, 10].getD t 0
def sb47 : ℕ → ℤ := fun t => [8, 32, -28, -4, 4, -20, 28, 30, -30, -16].getD t 0
def sc47 : ℕ → ℤ := fun t => [18, 24, 34, 44, -44, -22, -18, -34, 22, -24].getD t 0
def sd47 : ℕ → ℤ := fun t => [26, -26, -40, 2, 14, -14, -38, 38, 40, -2].getD t 0
def k47_0 : ℕ → ℤ := fun r => [-36, 8, -16, -20, 32, 12, -12].getD r 0
def k47_1 : ℕ → ℤ := fun r => [-8, -32, -12, 12, 20, -36, 16].getD r 0
def k47_2 : ℕ → ℤ := fun r => [-36, 8, 32, 12, -16, -20, -12].getD r 0
def k47_3 : ℕ → ℤ := fun r => [-8, -32, 20, -36, -12, 12, 16].getD r 0

theorem fc47_eq_gs : fc47 = gs 10 7 0 sa47 sb47 sc47 sd47 k47_0 k47_1 k47_2 k47_3 := by decide +kernel

theorem olh_47_40_four_circulant : IsOLH 47 40 fc47 := by
  rw [fc47_eq_gs]
  apply four_circulant 10 7 0 sa47 sb47 sc47 sd47 k47_0 k47_1 k47_2 k47_3 3328
  all_goals decide +kernel

/-- 48 runs: the four sequences and the four columns of the border. -/
def sa48 : ℕ → ℤ := fun t => [-7, -27, 33, 27, -33, -23, -21, 1, 23, -1].getD t 0
def sb48 : ℕ → ℤ := fun t => [5, -35, 19, -41, -47, -11, 35, 47, 11, 41].getD t 0
def sc48 : ℕ → ℤ := fun t => [-39, 31, 9, -31, -9, -13, -43, 37, -37, 43].getD t 0
def sd48 : ℕ → ℤ := fun t => [-25, -17, -3, -15, 17, 29, -29, -45, 45, 15].getD t 0
def k48_0 : ℕ → ℤ := fun r => [-39, -25, 5, 7, -13, -3, 19, 21].getD r 0
def k48_1 : ℕ → ℤ := fun r => [-25, 39, 7, -5, -3, 13, 21, -19].getD r 0
def k48_2 : ℕ → ℤ := fun r => [7, 5, 25, 39, 21, 19, 3, 13].getD r 0
def k48_3 : ℕ → ℤ := fun r => [-5, 7, -39, 25, -19, 21, -13, 3].getD r 0

theorem fc48_eq_gs : fc48 = gs 10 8 0 sa48 sb48 sc48 sd48 k48_0 k48_1 k48_2 k48_3 := by decide +kernel

theorem olh_48_40_four_circulant : IsOLH 48 40 fc48 := by
  rw [fc48_eq_gs]
  apply four_circulant 10 8 0 sa48 sb48 sc48 sd48 k48_0 k48_1 k48_2 k48_3 3200
  all_goals decide +kernel

/-- 49 runs: the four sequences and the four columns of the border. -/
def sa49 : ℕ → ℤ := fun t => [10, 34, -26, -34, -2, -24, 26, 24, 2, -14].getD t 0
def sb49 : ℕ → ℤ := fun t => [-44, -40, -6, -36, 6, 36, 40, 28, -48, 48].getD t 0
def sc49 : ℕ → ℤ := fun t => [12, -38, 32, 42, 4, -42, -4, -32, 38, -20].getD t 0
def sd49 : ℕ → ℤ := fun t => [16, -30, 18, 22, -22, -46, -8, 46, -18, 30].getD t 0
def k49_0 : ℕ → ℤ := fun r => [-44, -10, 12, 16, -20, -8, 14, 28].getD r 0
def k49_1 : ℕ → ℤ := fun r => [-10, 44, 16, -12, -8, 20, -28, 14].getD r 0
def k49_2 : ℕ → ℤ := fun r => [-16, -12, -10, -44, 14, 28, 20, 8].getD r 0
def k49_3 : ℕ → ℤ := fun r => [12, -16, 44, -10, -28, 14, 8, -20].getD r 0

theorem fc49_eq_gs : fc49 = gs 10 8 1 sa49 sb49 sc49 sd49 k49_0 k49_1 k49_2 k49_3 := by decide +kernel

theorem olh_49_40_four_circulant : IsOLH 49 40 fc49 := by
  rw [fc49_eq_gs]
  apply four_circulant 10 8 1 sa49 sb49 sc49 sd49 k49_0 k49_1 k49_2 k49_3 3880
  all_goals decide +kernel

/-- 51 runs: the four sequences and the four columns of the border. -/
def sa51 : ℕ → ℤ := fun t => [20, 34, 30, -28, -42, 50, 42, -50, 28, 0, -34].getD t 0
def sb51 : ℕ → ℤ := fun t => [4, -2, 8, 32, -46, -32, -12, 12, 46, 2, -8].getD t 0
def sc51 : ℕ → ℤ := fun t => [22, -18, 24, -14, 14, -16, 18, -48, 48, -24, 16].getD t 0
def sd51 : ℕ → ℤ := fun t => [40, 26, 36, -44, 6, -26, -6, -36, -38, 38, 44].getD t 0
def k51_0 : ℕ → ℤ := fun r => [-20, -30, 4, 22, 40, 10, -10].getD r 0
def k51_1 : ℕ → ℤ := fun r => [-30, -20, -4, -22, -10, 10, 40].getD r 0
def k51_2 : ℕ → ℤ := fun r => [-40, 10, -22, 4, -10, -30, -20].getD r 0
def k51_3 : ℕ → ℤ := fun r => [10, -40, 22, -4, -20, -30, -10].getD r 0

theorem fc51_eq_gs : fc51 = gs 11 7 0 sa51 sb51 sc51 sd51 k51_0 k51_1 k51_2 k51_3 := by decide +kernel

theorem olh_51_44_four_circulant : IsOLH 51 44 fc51 := by
  rw [fc51_eq_gs]
  apply four_circulant 11 7 0 sa51 sb51 sc51 sd51 k51_0 k51_1 k51_2 k51_3 3600
  all_goals decide +kernel

/-- 52 runs: the four sequences and the four columns of the border. -/
def sa52 : ℕ → ℤ := fun t => [25, -21, 39, -39, 49, 27, -11, 11, -49, 21, 47, -47].getD t 0
def sb52 : ℕ → ℤ := fun t => [9, -33, -29, -3, -9, -1, 29, 17, 3, -17, 1, 33].getD t 0
def sc52 : ℕ → ℤ := fun t => [15, -31, 41, -23, 31, 23, -41, -51, -13, -45, 13, 51].getD t 0
def sd52 : ℕ → ℤ := fun t => [35, 37, -35, -37, -7, 5, -43, -5, 19, 7, -19, 43].getD t 0
def k52_0 : ℕ → ℤ := fun r => [-45, -27, -25, 15].getD r 0
def k52_1 : ℕ → ℤ := fun r => [-27, 45, -15, -25].getD r 0
def k52_2 : ℕ → ℤ := fun r => [-25, -15, 45, -27].getD r 0
def k52_3 : ℕ → ℤ := fun r => [15, -25, -27, -45].getD r 0

theorem fc52_eq_gs : fc52 = gs 12 4 0 sa52 sb52 sc52 sd52 k52_0 k52_1 k52_2 k52_3 := by decide +kernel

theorem olh_52_48_four_circulant : IsOLH 52 48 fc52 := by
  rw [fc52_eq_gs]
  apply four_circulant 12 4 0 sa52 sb52 sc52 sd52 k52_0 k52_1 k52_2 k52_3 3604
  all_goals decide +kernel

/-- 53 runs: the four sequences and the four columns of the border. -/
def sa53 : ℕ → ℤ := fun t => [-18, 16, -40, 2, 42, 40, -16, -42, 32, 24, -24].getD t 0
def sb53 : ℕ → ℤ := fun t => [52, 22, 38, -38, 30, -10, 10, 34, -34, -22, -30].getD t 0
def sc53 : ℕ → ℤ := fun t => [4, 28, 50, -12, 12, -46, -28, -50, 46, -14, 14].getD t 0
def sd53 : ℕ → ℤ := fun t => [6, 44, 20, -20, 26, -48, -26, 36, -44, -36, 48].getD t 0
def k53_0 : ℕ → ℤ := fun r => [4, 6, 18, 52, -2, -32, 8, -8].getD r 0
def k53_1 : ℕ → ℤ := fun r => [6, -4, -52, 18, 8, -8, -32, -2].getD r 0
def k53_2 : ℕ → ℤ := fun r => [18, 52, -4, -6, -8, 8, -2, -32].getD r 0
def k53_3 : ℕ → ℤ := fun r => [-52, 18, -6, 4, -32, -2, -8, 8].getD r 0

theorem fc53_eq_gs : fc53 = gs 11 8 1 sa53 sb53 sc53 sd53 k53_0 k53_1 k53_2 k53_3 := by decide +kernel

theorem olh_53_44_four_circulant : IsOLH 53 44 fc53 := by
  rw [fc53_eq_gs]
  apply four_circulant 11 8 1 sa53 sb53 sc53 sd53 k53_0 k53_1 k53_2 k53_3 4236
  all_goals decide +kernel

/-- 55 runs: the four sequences and the four columns of the border. -/
def sa55 : ℕ → ℤ := fun t => [12, -32, 42, 52, -42, 0, 48, -48, -52, 32, 24, 36].getD t 0
def sb55 : ℕ → ℤ := fun t => [6, 8, 10, -8, -2, 50, -10, -18, 34, -34, 2, -50].getD t 0
def sc55 : ℕ → ℤ := fun t => [28, 14, -14, -54, 22, -22, 16, -20, -28, 20, -16, 54].getD t 0
def sd55 : ℕ → ℤ := fun t => [44, -26, 4, -38, -44, -40, 38, 46, 40, -4, 26, -46].getD t 0
def k55_0 : ℕ → ℤ := fun r => [-12, -24, -36, 6, -18, 30, -30].getD r 0
def k55_1 : ℕ → ℤ := fun r => [-6, -24, 18, -30, 30, -12, -36].getD r 0
def k55_2 : ℕ → ℤ := fun r => [-12, -24, -36, -18, 6, -30, 30].getD r 0
def k55_3 : ℕ → ℤ := fun r => [-6, -24, 18, 30, -30, -36, -12].getD r 0

theorem fc55_eq_gs : fc55 = gs 12 7 0 sa55 sb55 sc55 sd55 k55_0 k55_1 k55_2 k55_3 := by decide +kernel

theorem olh_55_48_four_circulant : IsOLH 55 48 fc55 := by
  rw [fc55_eq_gs]
  apply four_circulant 12 7 0 sa55 sb55 sc55 sd55 k55_0 k55_1 k55_2 k55_3 4176
  all_goals decide +kernel

/-- 56 runs: the four sequences and the four columns of the border. -/
def sa56 : ℕ → ℤ := fun t => [29, 23, 41, -23, -19, 7, 19, -25, -7, 5, -5, -41, 25].getD t 0
def sb56 : ℕ → ℤ := fun t => [51, -21, -13, -17, 13, 21, -45, 17, 11, 39, 45, -11, -39].getD t 0
def sc56 : ℕ → ℤ := fun t => [27, 49, 43, -49, -9, -33, -53, -1, 1, 53, -43, 9, 33].getD t 0
def sd56 : ℕ → ℤ := fun t => [3, -55, 37, -31, 55, 31, -35, 35, -15, -37, -47, 47, 15].getD t 0
def k56_0 : ℕ → ℤ := fun r => [-29, 3, 27, 51].getD r 0
def k56_1 : ℕ → ℤ := fun r => [-51, -27, 3, -29].getD r 0
def k56_2 : ℕ → ℤ := fun r => [-27, 51, -29, -3].getD r 0
def k56_3 : ℕ → ℤ := fun r => [-3, -29, -51, 27].getD r 0

theorem fc56_eq_gs : fc56 = gs 13 4 0 sa56 sb56 sc56 sd56 k56_0 k56_1 k56_2 k56_3 := by decide +kernel

theorem olh_56_52_four_circulant : IsOLH 56 52 fc56 := by
  rw [fc56_eq_gs]
  apply four_circulant 13 4 0 sa56 sb56 sc56 sd56 k56_0 k56_1 k56_2 k56_3 4180
  all_goals decide +kernel

/-- 57 runs: the four sequences and the four columns of the border. -/
def sa57 : ℕ → ℤ := fun t => [38, -20, -26, 26, 8, 24, -42, -24, 42, -8, 6, 20, -6].getD t 0
def sb57 : ℕ → ℤ := fun t => [44, -14, 22, 40, 18, -18, -22, 48, -40, -48, -12, 14, 12].getD t 0
def sc57 : ℕ → ℤ := fun t => [32, 4, 46, 30, -10, -4, 10, -52, -46, 52, -54, 54, -30].getD t 0
def sd57 : ℕ → ℤ := fun t => [2, 28, 50, -56, -34, -50, -28, 34, 56, -16, -36, 16, 36].getD t 0
def k57_0 : ℕ → ℤ := fun r => [-38, 2, 32, 44].getD r 0
def k57_1 : ℕ → ℤ := fun r => [-44, -32, 2, -38].getD r 0
def k57_2 : ℕ → ℤ := fun r => [-32, 44, -38, -2].getD r 0
def k57_3 : ℕ → ℤ := fun r => [-2, -38, -44, 32].getD r 0

theorem fc57_eq_gs : fc57 = gs 13 4 1 sa57 sb57 sc57 sd57 k57_0 k57_1 k57_2 k57_3 := by decide +kernel

theorem olh_57_52_four_circulant : IsOLH 57 52 fc57 := by
  rw [fc57_eq_gs]
  apply four_circulant 13 4 1 sa57 sb57 sc57 sd57 k57_0 k57_1 k57_2 k57_3 4408
  all_goals decide +kernel

/-- 59 runs: the four sequences and the four columns of the border. -/
def sa59 : ℕ → ℤ := fun t => [52, 0, 12, 42, 58, 36, -48, -42, 48, -12, -36, -58].getD t 0
def sb59 : ℕ → ℤ := fun t => [2, -38, -40, 54, -24, 28, 22, -54, -28, 38, -22, 24].getD t 0
def sc59 : ℕ → ℤ := fun t => [8, 4, 56, 26, -30, 30, -32, 16, -56, 32, -26, -14].getD t 0
def sd59 : ℕ → ℤ := fun t => [10, -20, -34, -46, 34, -44, 20, -18, -50, 44, 46, 50].getD t 0
def k59_0 : ℕ → ℤ := fun r => [-52, -40, 4, -18, 2, 8, -14, 16, 10, 6, -6].getD r 0
def k59_1 : ℕ → ℤ := fun r => [-4, -18, -52, 40, -16, -8, -2, -6, 14, 10, 6].getD r 0
def k59_2 : ℕ → ℤ := fun r => [18, -4, -40, -52, 6, -8, 2, -6, 14, -10, -16].getD r 0
def k59_3 : ℕ → ℤ := fun r => [40, -52, 18, 4, -10, 16, 8, -6, -2, 6, -14].getD r 0

theorem fc59_eq_gs : fc59 = gs 12 11 0 sa59 sb59 sc59 sd59 k59_0 k59_1 k59_2 k59_3 := by decide +kernel

theorem olh_59_48_four_circulant : IsOLH 59 48 fc59 := by
  rw [fc59_eq_gs]
  apply four_circulant 12 11 0 sa59 sb59 sc59 sd59 k59_0 k59_1 k59_2 k59_3 5336
  all_goals decide +kernel

/-- 60 runs: the four sequences and the four columns of the border. -/
def sa60 : ℕ → ℤ := fun t => [43, -33, 33, -37, 7, -47, -55, 37, 47, 9, -7, 55, 1].getD t 0
def sb60 : ℕ → ℤ := fun t => [51, 23, 35, -23, -31, 29, 31, -15, 15, 21, -29, -35, -21].getD t 0
def sc60 : ℕ → ℤ := fun t => [13, 5, -59, 53, 27, -49, 49, 45, -5, 59, -53, -27, -45].getD t 0
def sd60 : ℕ → ℤ := fun t => [19, 25, -17, 57, -39, -11, -57, -41, 39, 41, 11, -25, 17].getD t 0
def k60_0 : ℕ → ℤ := fun r => [-43, 13, 19, 51, -1, -9, 3, -3].getD r 0
def k60_1 : ℕ → ℤ := fun r => [-51, 19, -13, -43, 3, -3, -9, -1].getD r 0
def k60_2 : ℕ → ℤ := fun r => [-13, -43, 51, -19, -3, 3, -1, -9].getD r 0
def k60_3 : ℕ → ℤ := fun r => [-19, -51, -43, 13, -9, -1, -3, 3].getD r 0

theorem fc60_eq_gs : fc60 = gs 13 8 0 sa60 sb60 sc60 sd60 k60_0 k60_1 k60_2 k60_3 := by decide +kernel

theorem olh_60_52_four_circulant : IsOLH 60 52 fc60 := by
  rw [fc60_eq_gs]
  apply four_circulant 13 8 0 sa60 sb60 sc60 sd60 k60_0 k60_1 k60_2 k60_3 5080
  all_goals decide +kernel

/-- 61 runs: the four sequences and the four columns of the border. -/
def sa61 : ℕ → ℤ := fun t => [-20, 32, -40, -6, -50, -34, 2, 50, 6, 40, 56, 34, -56].getD t 0
def sb61 : ℕ → ℤ := fun t => [48, -36, 18, 36, -28, -12, -22, 30, 12, 22, -18, -30, 28].getD t 0
def sc61 : ℕ → ℤ := fun t => [14, -4, 26, -46, -60, 60, -54, 52, -26, -52, 4, 46, 54].getD t 0
def sd61 : ℕ → ℤ := fun t => [38, 16, -42, -58, 24, 10, -16, -10, 44, -44, 42, -24, 58].getD t 0
def k61_0 : ℕ → ℤ := fun r => [14, 20, 38, 48, -2, -32, 8, -8].getD r 0
def k61_1 : ℕ → ℤ := fun r => [20, -14, -48, 38, 8, -8, -32, -2].getD r 0
def k61_2 : ℕ → ℤ := fun r => [48, -38, 20, -14, -8, 8, -2, -32].getD r 0
def k61_3 : ℕ → ℤ := fun r => [-38, -48, 14, 20, -32, -2, -8, 8].getD r 0

theorem fc61_eq_gs : fc61 = gs 13 8 1 sa61 sb61 sc61 sd61 k61_0 k61_1 k61_2 k61_3 := by decide +kernel

theorem olh_61_52_four_circulant : IsOLH 61 52 fc61 := by
  rw [fc61_eq_gs]
  apply four_circulant 13 8 1 sa61 sb61 sc61 sd61 k61_0 k61_1 k61_2 k61_3 5500
  all_goals decide +kernel

end OLHCirc
