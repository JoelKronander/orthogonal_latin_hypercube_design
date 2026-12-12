import Theorem1.SaturatedOdd
import Theorem1.Classes
import Theorem1.ThreeSquares

/-!
# The odd run sizes: the residue classes of Theorem 1 as one bound, and the table of `designs/README.md`

The classes of odd run sizes are proved in `Theorem1/SaturatedOdd.lean` (`n − 1` columns),
`Theorem1/ThreeSquares.lean`, `Theorem1/PrimeDividesNPlusOne.lean` and `Theorem1/Classes.lean`.  This file
collects them.

* `odd_bound`: `theorem1_odd` without its last case (a prime that divides `n` to an odd power,
  `Theorem1/PrimeDividesN.lean`) as one bound `oddBound n` for an odd run size `n ≥ 3`;
* `odd_bound_upto_61`: these bounds for the odd run sizes from 5 to 61.  The last case of `theorem1_odd`
  gives one column less at 33, 35 and 51 runs (`table_upper_bounds` in `Remarks.lean`).
-/

namespace OLHForms

/-! ## Bounds on the number of columns -/

/-- If no design with `n` runs has `t` columns, every design with `n` runs has fewer. -/
theorem lt_of_no_olh {n t k : ℕ} (hno : ¬ ∃ D : List (List Int), OLH.IsOLH n t D)
    {D : List (List Int)} (h : OLH.IsOLH n k D) : k < t := by
  by_contra hk
  exact hno (OLH.exists_fewer (by omega) ⟨D, h⟩)

/-- The bound of `theorem1_odd` for an odd run size `n ≥ 3`, from the residue class of `n` and from whether
`n` is a square (the case of a prime that divides `n` to an odd power is not used here). -/
def oddBound (n : ℕ) : ℕ :=
  if n % 8 = 7 ∨ n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 21 then n - 4
  else if n % 8 = 5 ∨ n % 24 = 19 then n - 3
  else if n % 3 ≠ 0 ∧ (List.range (n + 1)).any (fun m => m * m == n) = true then n - 1
  else n - 2

/-- **The residue classes of Theorem 1 as one bound**: a design with an odd number `n ≥ 3` of runs has at most
`oddBound n` columns. -/
theorem odd_bound {n k : ℕ} {D : List (List Int)} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (h : OLH.IsOLH n k D) : k ≤ oddBound n := by
  unfold oddBound
  split_ifs with h1 h2 h3
  · have hno : ¬ ∃ D : List (List Int), OLH.IsOLH n (n - 3) D := by
      rintro ⟨D', h'⟩
      rcases h1 with h1 | h1
      · exact OLHCancel.no_olh_seven_mod_eight_three h1 D' h'
      · exact OLHCancel.no_olh_plus_three h1 D' h'
    have := lt_of_no_olh hno h
    omega
  · have hno : ¬ ∃ D : List (List Int), OLH.IsOLH n (n - 2) D := by
      rintro ⟨D', h'⟩
      rcases h2 with h2 | h2
      · exact OLHCancel.no_olh_five_mod_eight_two h2 D' h'
      · exact OLHCancel.no_olh_nineteen_two h2 D' h'
    have := lt_of_no_olh hno h
    omega
  · have := cols_lt_runs h (by omega)
    omega
  · have hno : ¬ ∃ D : List (List Int), OLH.IsOLH n (n - 1) D := by
      rintro ⟨D', h'⟩
      obtain ⟨_, h3', m, hm⟩ := saturated_only_odd_square hn D' h'
      apply h3
      refine ⟨h3', ?_⟩
      rw [List.any_eq_true]
      refine ⟨m, List.mem_range.mpr ?_, by simp [hm]⟩
      have : m ≤ m * m := Nat.le_mul_self m
      omega
    have := lt_of_no_olh hno h
    omega

/-! ## The bounds `oddBound n` for the odd run sizes from 5 to 61 -/

/-- The bounds `oddBound n` for the odd run sizes 5, 7, …, 61. -/
def oddBounds : List ℕ :=
  [2, 3, 7, 9, 9, 11, 13, 16, 17, 19, 24, 25, 26, 27, 31, 33, 33, 35, 37, 40, 41, 43, 48, 49,
    50, 51, 55, 57, 57]

/-- **Odd run sizes up to 61.** A design with `n = 2 i + 5 ≤ 61` runs has at most
`oddBounds[i]` columns. -/
theorem odd_bound_upto_61 {i k : ℕ} {D : List (List Int)} (hi : i < 29)
    (h : OLH.IsOLH (2 * i + 5) k D) : k ≤ oddBounds.getD i 0 := by
  have hb := odd_bound (by omega) (by omega) h
  have hc : oddBound (2 * i + 5) = oddBounds.getD i 0 := by
    have hall : ∀ j, j < 29 → oddBound (2 * j + 5) = oddBounds.getD j 0 := by decide
    exact hall i hi
  rw [← hc]
  exact hb

end OLHForms
