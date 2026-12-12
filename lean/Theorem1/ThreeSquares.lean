import Theorem1.Equations

/-!
# Theorem 1, the cell `n ≡ 3 (mod 8)`: three squares

Let `n ≡ 3 (mod 4)` and suppose an orthogonal Latin hypercube with `n` runs and `n − 3` columns exists.
The completion lemma leaves the three coordinate vectors, so `n` is a sum of three squares of rational
numbers: `X² + Y² + Z² = n w²` with integers and `w ≠ 0` (`rep_three_squares` in
`Theorem1/Equations.lean`).  This is impossible for `n ≡ 7 (mod 8)` (`no_three_squares`): if `w` is
even, so are `X`, `Y` and `Z`, and if `w` is odd, the right side is 7 modulo 8.
-/

open Finset

namespace OLHCancel

open OLHDist

theorem sq_mod_eight (x : ℤ) : x * x % 8 = 0 ∨ x * x % 8 = 1 ∨ x * x % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨
      x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [Int.mul_emod, h] <;> norm_num

theorem sq_mod_eight_odd (x : ℤ) (hx : x % 2 = 1) : x * x % 8 = 1 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [Int.mul_emod, h] <;> norm_num

theorem sq_mod_four (x : ℤ) : (x % 2 = 0 ∧ x * x % 4 = 0) ∨ (x % 2 = 1 ∧ x * x % 4 = 1) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩
  · exact Or.inr ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩
  · exact Or.inl ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩
  · exact Or.inr ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩

/-- A number `n ≡ 7 (mod 8)` is not a sum of three squares of rational numbers: `X² + Y² + Z² = n w²`
has no integer solution with `w ≠ 0`. -/
theorem no_three_squares {n : ℤ} (hn : n % 8 = 7) : ∀ (m : ℕ) (X Y Z w : ℤ), w.natAbs = m → w ≠ 0 →
    X * X + Y * Y + Z * Z = n * (w * w) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X Y Z w hm hw h
    by_cases hodd : w % 2 = 1
    · have h1 := sq_mod_eight_odd w hodd
      have h2 : n * (w * w) % 8 = 7 := by rw [Int.mul_emod, hn, h1]; norm_num
      have hX := sq_mod_eight X
      have hY := sq_mod_eight Y
      have hZ := sq_mod_eight Z
      rw [← h] at h2
      omega
    · obtain ⟨w', rfl⟩ : ∃ w', w = 2 * w' := ⟨w / 2, by omega⟩
      have e4 : n * (2 * w' * (2 * w')) = 4 * (n * (w' * w')) := by ring
      have h4 : (X * X + Y * Y + Z * Z) % 4 = 0 := by rw [h, e4]; omega
      have hX := sq_mod_four X
      have hY := sq_mod_four Y
      have hZ := sq_mod_four Z
      obtain ⟨X', rfl⟩ : ∃ X', X = 2 * X' := ⟨X / 2, by omega⟩
      obtain ⟨Y', rfl⟩ : ∃ Y', Y = 2 * Y' := ⟨Y / 2, by omega⟩
      obtain ⟨Z', rfl⟩ : ∃ Z', Z = 2 * Z' := ⟨Z / 2, by omega⟩
      have h' : X' * X' + Y' * Y' + Z' * Z' = n * (w' * w') := by
        have e5 : 4 * (X' * X' + Y' * Y' + Z' * Z') = 4 * (n * (w' * w')) := by linear_combination h
        linarith
      have hw' : w' ≠ 0 := by rintro rfl; exact hw (by norm_num)
      have hlt : w'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        have hpos := Int.natAbs_pos.mpr hw'
        rw [h2]; omega
      exact ih _ hlt X' Y' Z' w' rfl hw' h'

/-- **Theorem 1, the cell `n ≡ 3 (mod 8)`.**  If `n ≡ 7 (mod 8)`, no orthogonal Latin hypercube has `n`
runs and `n − 3` columns. -/
theorem no_olh_seven_mod_eight_three {n : ℕ} (h8 : n % 8 = 7) (rows : List (List ℤ)) :
    ¬ OLH.IsOLH n (n - 3) rows := by
  intro h
  obtain ⟨X, Y, Z, w, hw, hZ⟩ := rep_three_squares (by omega) rows h
  exact no_three_squares (n := (n : ℤ)) (by omega) _ X Y Z w rfl hw hZ

end OLHCancel
