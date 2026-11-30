/-!
# The border equation of the two-circulant construction

For run sizes `n` divisible by 4, the two-row border `(u, r)`, `(r, -u)` of Proposition 2 needs
`u² + r² = 2(n² - 1)/3`, written here as `3 (u² + r²) + 2 = 2 n²`.

* `border_shape`: every solution in natural numbers has `u` and `r` odd, different, and below `n`,
  so `u` and `r` are two different positive levels.
* `law_of_border`: a solution gives a solution of the equation of the two-squares law.

The converse (the law's equation solvable ⇒ the border equation solvable) uses the classical theorem
on sums of two squares and is not formalised.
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

/-- A solution of the border equation gives a solution of the equation of the two-squares law. -/
theorem law_of_border (n u r : Int) (h : 3 * (u * u + r * r) = 2 * (n * n - 1)) :
    ∃ x y z : Int, z ≠ 0 ∧ x * x + y * y = 3 * (n * n - 1) * (z * z) :=
  ⟨3 * (u + r), 3 * (r - u), 2, by decide, by grind⟩

#print axioms border_shape
#print axioms law_of_border

end OLH
