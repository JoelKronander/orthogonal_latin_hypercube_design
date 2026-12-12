import Theorem1.Equations

/-!
# Section 3, odd run sizes: three bounds from the squares modulo small numbers

For `n ≡ 1 (mod 4)` the completion lemma gives integers with `Y² + S (X₁² + X₂²) = n W²` and `W ≠ 0`
for a design with `n − 3` columns, and the same with `X₂ = 0` for a design with `n − 2` columns
(`rep_three_cols` and `rep_two_cols` in `Theorem1/Equations.lean`).

* `no_olh_five_mod_eight_two`: no design has `n ≡ 5 (mod 8)` runs and `n − 2` columns.  Here `S` is 8
  times an odd number.  If `W` is odd, the equation is `Y² ≡ 5 (mod 8)`.  So `W` and `Y` are even, and
  after division by 4 an odd `X` gives `(W/2)² − (Y/2)² ≡ 2 (mod 4)` (`no_rep_five`).
* `no_olh_thirteen_ten`: no design has 13 runs and 10 columns.  Here `S = 728 = 7 · 104`, and the
  equation is read modulo 7 (`no_rep_thirteen`).
* `no_olh_thirty_three`: no design has 33 runs and 31 columns.  Here `S = 11968 ≡ 1 (mod 3)`, and the
  equation is read modulo 3 (`no_rep_thirty_three`).

The paper takes the integers without a common factor.  Here a solution in which the prime divides all
the integers gives a solution with a smaller `W`, and the induction is on the absolute value of `W`.
-/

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

/-- A square is 0 or 1 modulo 3, and it is 0 only for a multiple of 3. -/
theorem sq_mod_three (x : ℤ) : (x % 3 = 0 ∧ x * x % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x * x % 3 = 1) := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl ⟨h, by rw [Int.mul_emod, h]; norm_num⟩
  · exact Or.inr ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩
  · exact Or.inr ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩

/-- A square is 0, 1, 2 or 4 modulo 7, and it is 0 only for a multiple of 7. -/
theorem sq_mod_seven (x : ℤ) :
    (x % 7 = 0 ∧ x * x % 7 = 0) ∨
      (x % 7 ≠ 0 ∧ (x * x % 7 = 1 ∨ x * x % 7 = 2 ∨ x * x % 7 = 4)) := by
  have h : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    omega
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by rw [Int.mul_emod, h]; norm_num⟩
  · exact Or.inr ⟨by omega, Or.inl (by rw [Int.mul_emod, h]; norm_num)⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inr (by rw [Int.mul_emod, h]; norm_num))⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inl (by rw [Int.mul_emod, h]; norm_num))⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inl (by rw [Int.mul_emod, h]; norm_num))⟩
  · exact Or.inr ⟨by omega, Or.inr (Or.inr (by rw [Int.mul_emod, h]; norm_num))⟩
  · exact Or.inr ⟨by omega, Or.inl (by rw [Int.mul_emod, h]; norm_num)⟩

/-! ## `n ≡ 5 (mod 8)` and `n − 2` columns -/

/-- For `n ≡ 5 (mod 8)` and `S ≡ 8 (mod 16)` the equation `Y² + S X² = n W²` has no integer solution
with `W ≠ 0`. -/
theorem no_rep_five {n S : ℤ} (hn : n % 8 = 5) (hS : S % 16 = 8) :
    ∀ (m : ℕ) (X Y W : ℤ), W.natAbs = m → W ≠ 0 → Y * Y + S * (X * X) = n * (W * W) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X Y W hm hW h
    obtain ⟨σ, rfl⟩ : ∃ σ, S = 16 * σ + 8 := ⟨S / 16, by omega⟩
    by_cases hodd : W % 2 = 1
    · -- `W` odd: `Y² ≡ 5 (mod 8)`
      have hY := sq_mod_eight Y
      have h1 := sq_mod_eight_odd W hodd
      have h2 : n * (W * W) % 8 = 5 := by rw [Int.mul_emod, hn, h1]; norm_num
      have e8 : (16 * σ + 8) * (X * X) = 8 * ((2 * σ + 1) * (X * X)) := by ring
      rw [← h, e8] at h2
      omega
    · -- `W` even, so `Y` is even; divide by 4
      obtain ⟨W', rfl⟩ : ∃ W', W = 2 * W' := ⟨W / 2, by omega⟩
      have e4 : n * (2 * W' * (2 * W')) = 4 * (n * (W' * W')) := by ring
      have e8 : (16 * σ + 8) * (X * X) = 4 * ((4 * σ + 2) * (X * X)) := by ring
      have hY4 := sq_mod_four Y
      rw [e4, e8] at h
      obtain ⟨Y', rfl⟩ : ∃ Y', Y = 2 * Y' := ⟨Y / 2, by omega⟩
      have h' : Y' * Y' + (4 * σ + 2) * (X * X) = n * (W' * W') := by
        have e5 : 4 * (Y' * Y' + (4 * σ + 2) * (X * X)) = 4 * (n * (W' * W')) := by
          linear_combination h
        linarith
      have hW' : W' ≠ 0 := by rintro rfl; exact hW (by norm_num)
      have hlt : W'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        have hpos := Int.natAbs_pos.mpr hW'
        rw [h2]; omega
      by_cases hXodd : X % 2 = 1
      · -- `X` odd: `(W/2)² − (Y/2)² ≡ 2 (mod 4)`
        have hX4 := sq_mod_four X
        have hY' := sq_mod_four Y'
        have hW4 := sq_mod_four W'
        have hX1 : X * X % 4 = 1 := by omega
        have hσ : (4 * σ + 2) % 4 = 2 := by omega
        have hn4 : n % 4 = 1 := by omega
        have hP : (4 * σ + 2) * (X * X) % 4 = 2 := by rw [Int.mul_emod, hσ, hX1]; norm_num
        have hQ : n * (W' * W') % 4 = 0 ∨ n * (W' * W') % 4 = 1 := by
          rcases hW4 with ⟨_, e⟩ | ⟨_, e⟩
          · left; rw [Int.mul_emod, hn4, e]; norm_num
          · right; rw [Int.mul_emod, hn4, e]; norm_num
        rw [← h'] at hQ
        omega
      · -- `X` even: a smaller solution
        obtain ⟨X', rfl⟩ : ∃ X', X = 2 * X' := ⟨X / 2, by omega⟩
        have h'' : Y' * Y' + (16 * σ + 8) * (X' * X') = n * (W' * W') := by linear_combination h'
        exact ih _ hlt X' Y' W' rfl hW' h''

/-- **`n ≡ 5 (mod 8)`.**  No orthogonal Latin hypercube has `n` runs and `n − 2` columns. -/
theorem no_olh_five_mod_eight_two {n : ℕ} (h8 : n % 8 = 5) (rows : List (List ℤ)) :
    ¬ OLH.IsOLH n (n - 2) rows := by
  intro h
  obtain ⟨X, Y, W, hW, hZ⟩ := rep_two_cols (by omega) (by omega) rows h
  have hS16 : colN n % 16 = 8 := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (n : ℤ) = 8 * t + 5 := ⟨(n : ℤ) / 8, by omega⟩
    have h3 := three_colN n
    rw [ht] at h3
    have e : 3 * colN n = 512 * (t * (t * t)) + 960 * (t * t) + 592 * t + 120 := by rw [h3]; ring
    omega
  exact no_rep_five (n := (n : ℤ)) (S := colN n) (by omega) hS16 _ X Y W rfl hW hZ

/-! ## 13 runs and 10 columns -/

/-- `Y² + 728 (X₁² + X₂²) = 13 W²` has no integer solution with `W ≠ 0`.  Modulo 7 the equation is
`Y² + W² ≡ 0`, so 7 divides `Y` and `W`; then 49 divides `728 (X₁² + X₂²) = 7 · 104 (X₁² + X₂²)`, so 7
divides `X₁² + X₂²`, and with it `X₁` and `X₂`. -/
theorem no_rep_thirteen :
    ∀ (m : ℕ) (X1 X2 Y W : ℤ), W.natAbs = m → W ≠ 0 →
      Y * Y + 728 * (X1 * X1 + X2 * X2) = 13 * (W * W) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X1 X2 Y W hm hW h
    have hY := sq_mod_seven Y
    have hW7 := sq_mod_seven W
    have hY0 : Y % 7 = 0 := by omega
    have hW0 : W % 7 = 0 := by omega
    obtain ⟨Y', rfl⟩ : ∃ Y', Y = 7 * Y' := ⟨Y / 7, by omega⟩
    obtain ⟨W', rfl⟩ : ∃ W', W = 7 * W' := ⟨W / 7, by omega⟩
    have h1 : 7 * (Y' * Y') + 104 * (X1 * X1 + X2 * X2) = 91 * (W' * W') := by
      have e : 7 * (7 * (Y' * Y') + 104 * (X1 * X1 + X2 * X2)) = 7 * (91 * (W' * W')) := by
        linear_combination h
      linarith
    have hX1 := sq_mod_seven X1
    have hX2 := sq_mod_seven X2
    have hX10 : X1 % 7 = 0 := by omega
    have hX20 : X2 % 7 = 0 := by omega
    obtain ⟨X1', rfl⟩ : ∃ X1', X1 = 7 * X1' := ⟨X1 / 7, by omega⟩
    obtain ⟨X2', rfl⟩ : ∃ X2', X2 = 7 * X2' := ⟨X2 / 7, by omega⟩
    have h2 : Y' * Y' + 728 * (X1' * X1' + X2' * X2') = 13 * (W' * W') := by
      have e : 7 * (Y' * Y' + 728 * (X1' * X1' + X2' * X2')) = 7 * (13 * (W' * W')) := by
        linear_combination h1
      linarith
    have hW' : W' ≠ 0 := by rintro rfl; exact hW (by norm_num)
    have hlt : W'.natAbs < m := by
      rw [← hm, Int.natAbs_mul]
      have h7 : (7 : ℤ).natAbs = 7 := rfl
      have hpos := Int.natAbs_pos.mpr hW'
      rw [h7]; omega
    exact ih _ hlt X1' X2' Y' W' rfl hW' h2

/-- **13 runs.**  No orthogonal Latin hypercube has 13 runs and 10 columns. -/
theorem no_olh_thirteen_ten (rows : List (List ℤ)) : ¬ OLH.IsOLH 13 10 rows := by
  intro h
  obtain ⟨X1, X2, Y, W, hW, hZ⟩ := rep_three_cols (n := 13) (by norm_num) (by norm_num) rows h
  have hS : colN 13 = 728 := by
    have h3 := three_colN 13
    norm_num at h3
    omega
  rw [hS] at hZ
  exact no_rep_thirteen _ X1 X2 Y W rfl hW (by exact_mod_cast hZ)

/-! ## 33 runs and 31 columns -/

/-- `Y² + 11968 X² = 33 W²` has no integer solution with `W ≠ 0`.  Modulo 3 the equation is
`Y² + X² ≡ 0`, so 3 divides `Y` and `X`; then 9 divides `33 W²`, so 3 divides `W`. -/
theorem no_rep_thirty_three :
    ∀ (m : ℕ) (X Y W : ℤ), W.natAbs = m → W ≠ 0 →
      Y * Y + 11968 * (X * X) = 33 * (W * W) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X Y W hm hW h
    have hY := sq_mod_three Y
    have hX := sq_mod_three X
    have hY0 : Y % 3 = 0 := by omega
    have hX0 : X % 3 = 0 := by omega
    obtain ⟨Y', rfl⟩ : ∃ Y', Y = 3 * Y' := ⟨Y / 3, by omega⟩
    obtain ⟨X', rfl⟩ : ∃ X', X = 3 * X' := ⟨X / 3, by omega⟩
    have h1 : 3 * (Y' * Y') + 35904 * (X' * X') = 11 * (W * W) := by
      have e : 3 * (3 * (Y' * Y') + 35904 * (X' * X')) = 3 * (11 * (W * W)) := by
        linear_combination h
      linarith
    have hW3 := sq_mod_three W
    have hW0 : W % 3 = 0 := by omega
    obtain ⟨W', rfl⟩ : ∃ W', W = 3 * W' := ⟨W / 3, by omega⟩
    have h2 : Y' * Y' + 11968 * (X' * X') = 33 * (W' * W') := by
      have e : 3 * (Y' * Y' + 11968 * (X' * X')) = 3 * (33 * (W' * W')) := by
        linear_combination h1
      linarith
    have hW' : W' ≠ 0 := by rintro rfl; exact hW (by norm_num)
    have hlt : W'.natAbs < m := by
      rw [← hm, Int.natAbs_mul]
      have h3 : (3 : ℤ).natAbs = 3 := rfl
      have hpos := Int.natAbs_pos.mpr hW'
      rw [h3]; omega
    exact ih _ hlt X' Y' W' rfl hW' h2

/-- **33 runs.**  No orthogonal Latin hypercube has 33 runs and 31 columns. -/
theorem no_olh_thirty_three (rows : List (List ℤ)) : ¬ OLH.IsOLH 33 31 rows := by
  intro h
  obtain ⟨X, Y, W, hW, hZ⟩ := rep_two_cols (n := 33) (by norm_num) (by norm_num) rows h
  have hS : colN 33 = 11968 := by
    have h3 := three_colN 33
    norm_num at h3
    omega
  rw [hS] at hZ
  exact no_rep_thirty_three _ X Y W rfl hW (by exact_mod_cast hZ)

end OLHCancel
