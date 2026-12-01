import Theorem1.Criterion

/-!
# The border for `n − 2` columns (remark in Section 4.1)

For a run size `n` divisible by 4, the border of two rows `(u, r)`, `(r, −u)` in Proposition 1 needs
`u² + r² = 2(n² − 1)/3`, written here as `3(u² + r²) + 2 = 2n²`.

* `border_shape`: in every solution `u` and `r` are odd, different and smaller than `n`, so they are
  two different levels.
* `border_iff_law`: the border equation has a solution exactly when the equation
  `x² + y² = 3(n² − 1)z²` of Theorem 1 (a) has one.
-/

namespace OLH

theorem sq_mod8 (u : Nat) : u * u % 8 = 0 ∨ u * u % 8 = 1 ∨ u * u % 8 = 4 := by
  have h : u * u % 8 = (u % 8) * (u % 8) % 8 := Nat.mul_mod u u 8
  have hu : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨ u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6
      ∨ u % 8 = 7 := by omega
  rcases hu with e | e | e | e | e | e | e | e <;> rw [e] at h <;> omega

theorem odd_of_sq_mod8 (u : Nat) (h : u * u % 8 = 1) : u % 2 = 1 := by
  have h' : u * u % 8 = (u % 8) * (u % 8) % 8 := Nat.mul_mod u u 8
  have hu : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨ u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6
      ∨ u % 8 = 7 := by omega
  rcases hu with e | e | e | e | e | e | e | e <;> rw [e] at h' <;> omega

/-- Shape of the solutions of the border equation for run sizes divisible by 4. -/
theorem border_shape (n u r : Nat) (h4 : n % 4 = 0)
    (h : 3 * (u * u + r * r) + 2 = 2 * (n * n)) :
    u % 2 = 1 ∧ r % 2 = 1 ∧ u ≠ r ∧ u < n ∧ r < n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
  have hn : 4 * m * (4 * m) = 16 * (m * m) := Nat.mul_mul_mul_comm 4 m 4 m
  rw [hn] at h
  have hu := sq_mod8 u
  have hr := sq_mod8 r
  have hu1 : u * u % 8 = 1 := by omega
  have hr1 : r * r % 8 = 1 := by omega
  refine ⟨odd_of_sq_mod8 u hu1, odd_of_sq_mod8 r hr1, ?_, ?_, ?_⟩
  · intro e
    rw [e] at h
    omega
  · have : ¬ 4 * m ≤ u := by
      intro hle
      have := Nat.mul_le_mul hle hle
      rw [hn] at this
      omega
    omega
  · have : ¬ 4 * m ≤ r := by
      intro hle
      have := Nat.mul_le_mul hle hle
      rw [hn] at this
      omega
    omega

/-- A solution of the border equation gives a solution of the equation of Theorem 1 (a). -/
theorem law_of_border (n u r : Int) (h : 3 * (u * u + r * r) = 2 * (n * n - 1)) :
    ∃ x y z : Int, z ≠ 0 ∧ x * x + y * y = 3 * (n * n - 1) * (z * z) :=
  ⟨3 * (u + r), 3 * (r - u), 2, by decide, by grind⟩

/-- If the equation of Theorem 1 (a) has a solution, so has the border equation. -/
theorem border_of_law (n : ℕ) (hn : 2 ≤ n)
    (h : ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = 3 * ((n : ℤ) * n - 1) * (z * z)) :
    ∃ u r : ℕ, 3 * (u * u + r * r) + 2 = 2 * (n * n) := by
  have hnn : 4 ≤ n * n := by nlinarith
  have hpos : 0 < 3 * (n * n - 1) := by omega
  rw [← cast_law n (by omega), law_iff_sq_add_sq _ hpos] at h
  -- 3 divides n² - 1, because 3 divides 3 (n² - 1) to an even power
  have h3 := (sq_add_sq_iff_even _).mp h 3 Nat.prime_three (by norm_num)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.multiplicity_mul (by norm_num) (by omega), Nat.Prime.multiplicity_self] at h3
  have hv : 1 ≤ multiplicity 3 (n * n - 1) := by
    rcases Nat.eq_zero_or_pos (multiplicity 3 (n * n - 1)) with h0 | hp
    · rw [h0] at h3
      exact absurd h3 (by decide)
    · exact hp
  obtain ⟨W, hW⟩ := dvd_of_one_le_multiplicity hv
  rw [hW, show 3 * (3 * W) = 9 * W by ring, sq_add_sq_nine_mul] at h
  obtain ⟨a, b, hab⟩ := h
  -- 2 (a² + b²) = (a + b)² + (a - b)²
  rcases Nat.le_total a b with hle | hle
  · refine ⟨a + b, b - a, ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have e : a + d - a = d := by omega
    rw [e]
    have hn2 : n * n = 3 * W + 1 := by omega
    rw [hn2, hab]
    ring
  · refine ⟨a + b, a - b, ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have e : b + d - b = d := by omega
    rw [e]
    have hn2 : n * n = 3 * W + 1 := by omega
    rw [hn2, hab]
    ring

/-- The border equation and the equation of Theorem 1 (a) have a solution for the same `n`. -/
theorem border_iff_law (n : ℕ) (hn : 2 ≤ n) :
    (∃ u r : ℕ, 3 * (u * u + r * r) + 2 = 2 * (n * n)) ↔
      ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = 3 * ((n : ℤ) * n - 1) * (z * z) := by
  constructor
  · rintro ⟨u, r, h⟩
    apply law_of_border (n : ℤ) (u : ℤ) (r : ℤ)
    have hz : ((3 * (u * u + r * r) + 2 : ℕ) : ℤ) = ((2 * (n * n) : ℕ) : ℤ) := by rw [h]
    push_cast at hz
    linarith
  · exact border_of_law n hn

end OLH
