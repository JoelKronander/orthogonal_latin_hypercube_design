import Theorem1.Reduction

/-!
# Theorem 1 (b) for `n ≡ 7 (mod 8)`: three squares

Let `n ≡ 7 (mod 8)` and suppose an orthogonal Latin hypercube with `n` runs and `n − 3` columns exists.
Then 4 divides `n + 1`, and the reduction (`reduction` in `Theorem1/Reduction.lean`, with `r = 1`) gives
two orthogonal vectors `a'`, `b'` in `ℚ⁴` with `a' · a' = S n` and `b' · b' = S`.  The three imaginary
coordinates of the quaternion `conj(b') a'` have squares that sum to `S² n`.  So `n` is a sum of three
squares of rational numbers, which is impossible for `n ≡ 7 (mod 8)` (`no_three_squares`).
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

theorem dot_four (x y : ℕ → ℚ) : dot 4 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  unfold dot
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]

/-- **Theorem 1 (b), the class `n ≡ 7 (mod 8)`.**  No orthogonal Latin hypercube has `n` runs and `n − 3`
columns. -/
theorem no_olh_seven_mod_eight_three {n : ℕ} (h8 : n % 8 = 7) (rows : List (List ℤ)) :
    ¬ OLH.IsOLH n (n - 3) rows := by
  intro h
  obtain ⟨M, hM⟩ : ∃ M, n + 1 = 4 * M := ⟨(n + 1) / 4, by omega⟩
  have hSpos : (0 : ℤ) < colN n := colN_pos n (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℚ, S = ((colN n : ℤ) : ℚ) := ⟨_, rfl⟩
  -- the reduction: two orthogonal vectors with squared lengths S n and S
  obtain ⟨A, hA⟩ := reduction (k := n - 3) (by omega) hM (by omega) h
  have e2 : n + 1 - (n - 3) = 4 := by omega
  rw [← hS, e2] at hA
  obtain ⟨a', ea⟩ : ∃ a' : ℕ → ℚ, a' = A 0 := ⟨_, rfl⟩
  obtain ⟨b', eb⟩ : ∃ b' : ℕ → ℚ, b' = A 1 := ⟨_, rfl⟩
  have ha' : dot 4 a' a' = S * n := by rw [ea, hA 0 (by norm_num) 0 (by norm_num)]; simp
  have hb' : dot 4 b' b' = S := by rw [eb, hA 1 (by norm_num) 1 (by norm_num)]; simp
  have hab' : dot 4 a' b' = 0 := by rw [ea, eb, hA 0 (by norm_num) 1 (by norm_num)]; simp
  rw [dot_four] at ha' hb' hab'
  -- the quaternion conj(b') a'
  obtain ⟨c1, hc1⟩ : ∃ c : ℚ, c = b' 0 * a' 1 - b' 1 * a' 0 - b' 2 * a' 3 + b' 3 * a' 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℚ, c = b' 0 * a' 2 + b' 1 * a' 3 - b' 2 * a' 0 - b' 3 * a' 1 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : ℚ, c = b' 0 * a' 3 - b' 1 * a' 2 + b' 2 * a' 1 - b' 3 * a' 0 := ⟨_, rfl⟩
  have hkey : c1 * c1 + c2 * c2 + c3 * c3 = S * S * (n : ℚ) := by
    rw [hc1, hc2, hc3]
    linear_combination (a' 0 * a' 0 + a' 1 * a' 1 + a' 2 * a' 2 + a' 3 * a' 3) * hb' + S * ha'
      - (a' 0 * b' 0 + a' 1 * b' 1 + a' 2 * b' 2 + a' 3 * b' 3) * hab'
  rw [hS] at hkey
  -- integers
  have d1 := Rat.mul_den_eq_num c1
  have d2 := Rat.mul_den_eq_num c2
  have d3 := Rat.mul_den_eq_num c3
  have hQ : ((c1.num * (c2.den : ℤ) * (c3.den : ℤ) * (c1.num * (c2.den : ℤ) * (c3.den : ℤ))
        + c2.num * (c1.den : ℤ) * (c3.den : ℤ) * (c2.num * (c1.den : ℤ) * (c3.den : ℤ))
        + c3.num * (c1.den : ℤ) * (c2.den : ℤ) * (c3.num * (c1.den : ℤ) * (c2.den : ℤ)) : ℤ) : ℚ)
      = (((n : ℤ) * (colN n * (c1.den : ℤ) * (c2.den : ℤ) * (c3.den : ℤ)
          * (colN n * (c1.den : ℤ) * (c2.den : ℤ) * (c3.den : ℤ))) : ℤ) : ℚ) := by
    push_cast
    rw [← d1, ← d2, ← d3]
    linear_combination ((c1.den : ℚ) * (c2.den : ℚ) * (c3.den : ℚ)) ^ 2 * hkey
  have hZ := (Int.cast_inj (α := ℚ)).mp hQ
  have hw0 : colN n * (c1.den : ℤ) * (c2.den : ℤ) * (c3.den : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hSpos.ne' (by exact_mod_cast c1.den_ne_zero))
      (by exact_mod_cast c2.den_ne_zero)) (by exact_mod_cast c3.den_ne_zero)
  exact no_three_squares (n := (n : ℤ)) (by omega) _ _ _ _ _ rfl hw0 hZ

end OLHCancel
