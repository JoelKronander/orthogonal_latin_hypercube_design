import Theorem1
import Theorem2
import Theorem3
import Theorem4
import Theorem5
import Theorem6
import Remarks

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

/-- The definition accepts the design with 4 runs and 2 columns of Figure 3, -/
example : IsOLH 4 2 [[-3, -1], [-1, 3], [1, -3], [3, 1]] := by unfold IsOLH; decide +kernel

/-- rejects a table whose two columns are not orthogonal, -/
example : ¬ IsOLH 2 2 [[-1, -1], [1, 1]] := by unfold IsOLH; decide +kernel

/-- and rejects a table whose column is not a rearrangement of the levels. -/
example : ¬ IsOLH 4 1 [[-3], [-3], [1], [3]] := by unfold IsOLH; decide +kernel

/-! ## Theorem 1 -/

/-- (a): `k*(4) ≤ 2`, `k*(8) ≤ 5` and `k*(12) ≤ 9`. -/
example : ColsLe 4 2 := theorem1_a (by norm_num) (by norm_num)
example : ColsLe 8 5 := theorem1_a_mod_twelve (n := 8) (by norm_num) (by norm_num)
example : ColsLe 12 9 := theorem1_a_mod_twelve (n := 12) (by norm_num) (by norm_num)

/-- (a), the condition: 8 runs do not have 6 columns, because `3 · 63 = 189` is not a sum of two
squares. -/
example : ¬ HasOLH 8 6 := fun h => by
  obtain ⟨a, b, hab⟩ := theorem1_a_sum_of_two_squares (n := 8) (by norm_num) (by norm_num) h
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

/-- (b): `k*(5) ≤ 2`, `k*(7) ≤ 3` and `k*(9) ≤ 7`. -/
example : ColsLe 5 2 := (theorem1_b (n := 5) (by norm_num)).2.1 (by norm_num)
example : ColsLe 7 3 := (theorem1_b (n := 7) (by norm_num)).2.2 (by norm_num)
example : ColsLe 9 7 := (theorem1_b (n := 9) (by norm_num)).1 (by norm_num)

/-! ## Theorem 2 -/

/-- The upper bound for 52 runs. -/
example : ColsLe 52 50 := theorem2_upper.2.2.2.2.2.1

/-! ## Theorem 3 -/

/-- `k*(4) = 2`, `k*(16) = 14` and `k*(256) = 254`. -/
example : KStar 4 2 :=
  ⟨by simpa using (theorem3_b 2 le_rfl).mpr ⟨1, rfl⟩, theorem1_a (by norm_num) (by norm_num)⟩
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

/-! ## Theorem 4 -/

/-- (b) for `q = 3`, `7` and `11`: 36 runs have 3 columns, 196 runs have 7 and 484 runs have 11. -/
example : HasOLH 36 3 :=
  theorem4_b (q := 3) (Nat.Prime.isPrimePow (by decide)) (by norm_num)

example : HasOLH 196 7 :=
  theorem4_b (q := 7) (Nat.Prime.isPrimePow (by decide)) (by norm_num)

example : HasOLH 484 11 :=
  theorem4_b (q := 11) (Nat.Prime.isPrimePow (by decide)) (by norm_num)

/-- (c) for `k = 2`: 10368 runs have 2 columns. -/
example : HasOLH 10368 2 := theorem4_c 2 le_rfl 10368 (by norm_num) (by norm_num)

/-- (a) for `k = 100`. -/
example : ∃ N, ∀ n, n % 4 ≠ 2 → N ≤ n → HasOLH n 100 := theorem4_a 100

/-! ## Theorems 5 and 6, for the design with 4 runs and 2 columns -/

/-- Theorem 5: two of its runs are at squared distance at most `2kS/n = 20`. -/
example : ∃ i j, i < 4 ∧ j < 4 ∧ i ≠ j ∧
    3 * sqdist ([[-3, -1], [-1, 3], [1, -3], [3, 1]].getD i [])
      ([[-3, -1], [-1, 3], [1, -3], [3, 1]].getD j []) ≤ 2 * ((2 : ℕ) : ℤ) * (((4 : ℕ) : ℤ) ^ 2 - 1) :=
  theorem5_bound 4 2 _ olh_4_2 (by norm_num)

/-- Theorem 6: `(4² − 1)/3 = 5` is squarefree, so its runs split into two parts of two. -/
example : ∃ e : ℕ → ℤ, (∀ i < 4, e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range 4, e i = 0 := by
  obtain ⟨e, h1, h2, -⟩ := theorem6 (n := 4) (rows := [[-3, -1], [-1, 3], [1, -3], [3, 1]])
    le_rfl (by norm_num) (by norm_num)
    (by rw [show (4 * 4 - 1) / 3 = 5 from rfl]; exact Irreducible.squarefree Nat.prime_five) olh_4_2
  exact ⟨e, h1, h2⟩

end OLH
