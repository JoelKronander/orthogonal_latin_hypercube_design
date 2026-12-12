import Theorem1
import OddBounds
import Theorem2
import Theorem3
import Theorem4
import Theorem5
import Remarks
import FurtherDistances

/-!
# The theorems at concrete run sizes

Every example below applies a theorem of the paper as it is stated.  So the examples show that the
hypotheses of the theorems can be met, and that their conclusions are the facts that the paper states
for small run sizes.  No other file uses this one.
-/

namespace OLH

open Finset

/-! ## The definitions -/

/-- `k*(n)` is one number: two values for the same `n` are equal. -/
example (n k k' : ℕ) (h : KStar n k) (h' : KStar n k') : k = k' := by
  obtain ⟨⟨D, hD⟩, c⟩ := h
  obtain ⟨⟨D', hD'⟩, c'⟩ := h'
  exact Nat.le_antisymm (c' k D hD) (c k' D' hD')

/-- The definition accepts the design with 4 runs and 2 columns of Figure 1, -/
example : IsOLH 4 2 [[-3, -1], [-1, 3], [1, -3], [3, 1]] := by unfold IsOLH; decide +kernel

/-- rejects a table whose two columns are not orthogonal, -/
example : ¬ IsOLH 2 2 [[-1, -1], [1, 1]] := by unfold IsOLH; decide +kernel

/-- and rejects a table whose column is not a rearrangement of the levels. -/
example : ¬ IsOLH 4 1 [[-3], [-3], [1], [3]] := by unfold IsOLH; decide +kernel

/-! ## Theorem 1 -/

/-- Multiples of 4: `k*(4) ≤ 2`, `k*(8) ≤ 5` and `k*(12) ≤ 9`. -/
example : ColsLe 4 2 := (theorem1 (by norm_num) (by norm_num)).1
example : ColsLe 8 5 := theorem1_mod_twelve (n := 8) (by norm_num) (by norm_num)
example : ColsLe 12 9 := theorem1_mod_twelve (n := 12) (by norm_num) (by norm_num)

/-- Theorem 1: 8 runs do not have 6 columns, because `3 · 63 = 189` is not a sum of two
squares. -/
example : ¬ HasOLH 8 6 := fun h => by
  obtain ⟨a, b, hab⟩ := (theorem1 (n := 8) (by norm_num) (by norm_num)).2 h
  have ha : a ≤ 13 := by nlinarith
  have hb : b ≤ 13 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-- The remark on rational matrices: for 16 runs there are 14 mutually orthogonal rational vectors of
squared length `S` that sum to zero, because `3 · 255 = 765 = 27² + 6²`. -/
example : ∃ x : ℕ → ℕ → ℚ,
    (∀ l, l < 14 → ∀ l', l' < 14 →
      OLHCancel.dot 16 (x l) (x l') = if l = l' then ((OLHDist.colN 16 : ℤ) : ℚ) else 0) ∧
    (∀ l, l < 14 → ∑ i ∈ range 16, x l i = 0) :=
  (rational_matrices_iff (n := 16) (by norm_num) (by norm_num)).mpr ⟨27, 6, by norm_num⟩

/-- Odd `n`, from `OddBounds.lean`, which the paper does not print: `k*(5) ≤ 2` from the class 5
modulo 8; `k*(7) ≤ 3` and `k*(9) ≤ 7` from the conditions for every odd run size. -/
example : ColsLe 5 2 := five_mod_eight_bound (by norm_num)
example : ColsLe 7 3 := (odd_classes (n := 7) (by norm_num)).2.2 (by norm_num)
example : ColsLe 9 7 := (odd_classes (n := 9) (by norm_num)).1 (by norm_num)

/-! ## Theorem 2 -/

/-- The upper bounds for 16 and for 52 runs, and the one for 13 runs, which is not printed in the paper
(`OddBounds.lean`). -/
example : ColsLe 16 14 := theorem2_upper.1
example : ColsLe 52 50 := theorem2_upper.2.2.2
example : ColsLe 13 9 := four_odd_run_sizes.1

/-! ## Theorem 3 -/

/-- `k*(4) = 2`, `k*(16) = 14` and `k*(256) = 254`. -/
example : KStar 4 2 :=
  ⟨by simpa using (theorem3_b 2 le_rfl).mpr ⟨1, rfl⟩, (theorem1 (by norm_num) (by norm_num)).1⟩
example : KStar 16 14 := by simpa using theorem3_a 2 le_rfl
example : KStar 256 254 := by simpa using theorem3_a 3 (by norm_num)

/-- (b): 64 runs do not have 62 columns, because 6 is not a power of 2. -/
example : ¬ HasOLH 64 62 := fun h => by
  obtain ⟨k, hk⟩ := (theorem3_b 6 (by norm_num)).mp (by simpa using h)
  have : k ≤ 2 := by
    by_contra hc
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> omega

/-! ## Theorems 4 and 5, for the design with 4 runs and 2 columns -/

/-- Theorem 4: two of its runs are at squared distance at most `2kS/n = 20`. -/
example : ∃ i j, i < 4 ∧ j < 4 ∧ i ≠ j ∧
    3 * sqdist ([[-3, -1], [-1, 3], [1, -3], [3, 1]].getD i [])
      ([[-3, -1], [-1, 3], [1, -3], [3, 1]].getD j []) ≤ 2 * ((2 : ℕ) : ℤ) * (((4 : ℕ) : ℤ) ^ 2 - 1) :=
  theorem4_bound 4 2 _ olh_4_2 (by norm_num)

/-- Theorem 5: `(4² − 1)/3 = 5` is squarefree, so its runs split into two parts of two. -/
example : ∃ e : ℕ → ℤ, (∀ i < 4, e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range 4, e i = 0 := by
  obtain ⟨e, h1, h2, -⟩ := theorem5 (n := 4) (rows := [[-3, -1], [-1, 3], [1, -3], [3, 1]])
    le_rfl (by norm_num) (by norm_num)
    (by rw [show (4 * 4 - 1) / 3 = 5 from rfl]; exact Irreducible.squarefree Nat.prime_five) olh_4_2
  exact ⟨e, h1, h2⟩

end OLH
