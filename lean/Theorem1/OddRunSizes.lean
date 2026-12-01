import Theorem1.SaturatedOdd
import Theorem1.NineteenMod24

/-!
# The odd run sizes: Theorem 1 (b) as one bound, and Table 2

Theorem 1 (b) is proved in `Theorem1/SaturatedOdd.lean` (`n − 1` columns), `Theorem1/FiveModEight.lean`,
`Theorem1/ThreeSquares.lean`, `Theorem1/ClassesMod24.lean` and `Theorem1/NineteenMod24.lean`.  This file
collects it.

* `odd_bound`: Theorem 1 (b) as one bound `oddBound n` for an odd run size `n ≥ 3`;
* `odd_bound_upto_61`: the upper bounds of Table 2 for the odd run sizes from 5 to 61;
* `kstar_5`, `kstar_7`: `k*(5) = 2` and `k*(7) = 3`.
-/

namespace OLHForms

/-! ## Bounds on the number of columns -/

/-- If no design with `n` runs has `t` columns, every design with `n` runs has fewer. -/
theorem lt_of_no_olh {n t k : ℕ} (hno : ¬ ∃ D : List (List Int), OLH.IsOLH n t D)
    {D : List (List Int)} (h : OLH.IsOLH n k D) : k < t := by
  by_contra hk
  exact hno (OLH.exists_fewer (by omega) ⟨D, h⟩)

/-- The bound of Theorem 1 (b) for an odd run size `n ≥ 3`. -/
def oddBound (n : ℕ) : ℕ :=
  if n % 8 = 7 ∨ n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 21 then n - 4
  else if n % 8 = 5 ∨ n % 24 = 19 then n - 3
  else if n % 3 ≠ 0 ∧ (List.range (n + 1)).any (fun m => m * m == n) = true then n - 1
  else n - 2

/-- **Theorem 1 (b) as one bound**: a design with an odd number `n ≥ 3` of runs has at most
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

/-! ## Table 2: the upper bounds for the odd run sizes from 5 to 61 -/

/-- The upper bounds of Table 2 of the paper for the odd run sizes 5, 7, …, 61. -/
def oddBounds : List ℕ :=
  [2, 3, 7, 9, 9, 11, 13, 16, 17, 19, 24, 25, 26, 27, 31, 33, 33, 35, 37, 40, 41, 43, 48, 49,
    50, 51, 55, 57, 57]

/-- The bound of Theorem 1 (b) is the bound of Table 2. -/
theorem oddBounds_eq : (List.range 29).map (fun i => oddBound (2 * i + 5)) = oddBounds := by
  decide

/-- **Table 2, odd run sizes.** A design with `n = 2 i + 5 ≤ 61` runs has at most
`oddBounds[i]` columns. -/
theorem odd_bound_upto_61 {i k : ℕ} {D : List (List Int)} (hi : i < 29)
    (h : OLH.IsOLH (2 * i + 5) k D) : k ≤ oddBounds.getD i 0 := by
  have hb := odd_bound (by omega) (by omega) h
  have hc : oddBound (2 * i + 5) = oddBounds.getD i 0 := by
    have hall : ∀ j, j < 29 → oddBound (2 * j + 5) = oddBounds.getD j 0 := by decide
    exact hall i hi
  rw [← hc]
  exact hb

/-! ## The exact values for 5, 7 and 29 runs -/

/-- 5 runs, 2 columns. -/
def d5 : List (List Int) := [[-4, -4], [-2, 4], [0, 2], [2, 0], [4, -2]]

/-- 7 runs, 3 columns. -/
def d7 : List (List Int) :=
  [[-6, -6, -4], [-4, 0, 6], [-2, 4, 2], [0, 6, -2], [2, 2, -6], [4, -2, 4], [6, -4, 0]]

theorem olh_5_2 : OLH.IsOLH 5 2 d5 := by unfold OLH.IsOLH; decide +kernel

theorem olh_7_3 : OLH.IsOLH 7 3 d7 := by unfold OLH.IsOLH; decide +kernel

/-- `k*(5) = 2`. -/
theorem kstar_5 : (∃ D : List (List Int), OLH.IsOLH 5 2 D) ∧
    ∀ (k : ℕ) (D : List (List Int)), OLH.IsOLH 5 k D → k ≤ 2 :=
  ⟨⟨d5, olh_5_2⟩, fun _ _ h => odd_bound_upto_61 (i := 0) (by norm_num) h⟩

/-- `k*(7) = 3`. -/
theorem kstar_7 : (∃ D : List (List Int), OLH.IsOLH 7 3 D) ∧
    ∀ (k : ℕ) (D : List (List Int)), OLH.IsOLH 7 k D → k ≤ 3 :=
  ⟨⟨d7, olh_7_3⟩, fun _ _ h => odd_bound_upto_61 (i := 1) (by norm_num) h⟩

end OLHForms
