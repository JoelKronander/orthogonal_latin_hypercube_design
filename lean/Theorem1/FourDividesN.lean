import Theorem1.Completion

/-!
# Theorem 1, the column `n ≡ 0 (mod 4)`

When 4 divides `n`, the completion lemma (`completion_vec` in `Theorem1/Completion.lean`, with `r = 0`)
says that `S n` is a sum of `n − k` squares of rational numbers (`completion_four`).  With `S = n A` and
`N = 3(n² − 1) = 9A` this is the equation `A = (A t₁)² + … ` of the paper:

* `n − 1` columns: `N` would be the square of a rational number, and it is 5 modulo 8
  (`no_saturated_vec`, `no_saturated_of_four_dvd`);
* `n − 2` columns: `N = x² + y²` with rational `x` and `y` (`rat_sq_add_sq_vec`, `rat_sq_add_sq`), and so
  `x² + y² = N z²` with integers and `z ≠ 0` (`law_of_four_dvd`).

Everything is proved for rational vectors that are mutually orthogonal, have squared length `S` and sum
to zero, which is all that is used of a design.
-/

open Finset

namespace OLHCancel

open OLHDist

/-- **The completion lemma when 4 divides `n`.**  If `k` vectors with `n` rational coordinates are
mutually orthogonal, have squared length `S` and sum to zero, then `S n` is a sum of `n − k` squares of
rational numbers. -/
theorem completion_four {n k : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) (hk : k ≤ n) (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < k → ∀ l', l' < k →
      dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (hx1 : ∀ l, l < k → ∑ i ∈ range n, x l i = 0) :
    ∃ c : ℕ → ℚ, dot (n - k) c c = ((colN n : ℤ) : ℚ) * n := by
  obtain ⟨M, hM⟩ : ∃ M, n = 4 * M + 0 := ⟨n / 4, by omega⟩
  obtain ⟨c, hc⟩ := completion_vec (by omega) hM (by omega) x hxx hx1
  refine ⟨c, ?_⟩
  rw [wdot_zero] at hc
  have e : 0 + 4 * M - k = n - k := by omega
  rw [e] at hc
  exact hc

/-- **Multiples of 4, rational vectors.**  If 4 divides `n` and there are `n − 2` vectors with `n`
rational coordinates that are mutually orthogonal, have squared length `S` and sum to zero, then
`3(n² − 1) = p² + q²` with rational `p` and `q`. -/
theorem rat_sq_add_sq_vec {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < n - 2 → ∀ l', l' < n - 2 →
      dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (hx1 : ∀ l, l < n - 2 → ∑ i ∈ range n, x l i = 0) :
    ∃ p q : ℚ, p * p + q * q = 3 * ((n : ℚ) * n - 1) := by
  obtain ⟨c, h0⟩ := completion_four (k := n - 2) hn h4 (by omega) x hxx hx1
  have e : n - (n - 2) = 2 := by omega
  rw [e, dot_two] at h0
  have h3Sq : 3 * ((colN n : ℤ) : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 - 1) := by
    exact_mod_cast three_colN n
  have hn0 : (n : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  refine ⟨3 * c 0 / n, 3 * c 1 / n, ?_⟩
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_iff (mul_ne_zero hn0 hn0)]
  linear_combination 9 * h0 + (3 * (n : ℚ)) * h3Sq

/-- **Multiples of 4, the rational form.**  If 4 divides `n` and an orthogonal Latin hypercube with `n`
runs and `n − 2` columns exists, then `3(n² − 1) = x² + y²` with rational `x` and `y`. -/
theorem rat_sq_add_sq {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) {rows : List (List ℤ)}
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ x y : ℚ, x * x + y * y = 3 * ((n : ℚ) * n - 1) := by
  obtain ⟨x, hxx, hx1⟩ := olh_vectors h
  exact rat_sq_add_sq_vec hn h4 x hxx hx1

/-- When 4 divides `n`, the number `3(n² − 1)` is 5 modulo 8, so it is not the square of a rational
number. -/
theorem not_sq_three_mul {n : ℕ} (h4 : n % 4 = 0) (p : ℚ) : p * p ≠ 3 * ((n : ℚ) * n - 1) := by
  intro hp
  have hsq : IsSquare (((3 * ((n : ℤ) * n - 1) : ℤ)) : ℚ) := ⟨p, by push_cast; exact hp.symm⟩
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hsq
  obtain ⟨M, rfl⟩ : ∃ M, n = 4 * M := ⟨n / 4, by omega⟩
  have h8 : (z * z) % 8 = 0 ∨ (z * z) % 8 = 1 ∨ (z * z) % 8 = 4 := by
    rw [Int.mul_emod]
    have h : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨ z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6
        ∨ z % 8 = 7 := by omega
    rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  have e : (3 * (((4 * M : ℕ) : ℤ) * ((4 * M : ℕ) : ℤ) - 1)) % 8 = 5 := by
    push_cast
    have e1 : 3 * (4 * (M : ℤ) * (4 * (M : ℤ)) - 1) = 8 * (6 * ((M : ℤ) * M)) - 3 := by ring
    rw [e1]
    omega
  rw [hz] at e
  omega

/-- **No `n − 1` columns when 4 divides `n`, for rational vectors.**  The completion lemma
gives a rational number `a` with `a² = Sn`, so `3(n² − 1) = (3a/n)²` would be a square. -/
theorem no_saturated_vec {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < n - 1 → ∀ l', l' < n - 1 →
      dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (hx1 : ∀ l, l < n - 1 → ∑ i ∈ range n, x l i = 0) : False := by
  obtain ⟨c, h0⟩ := completion_four (k := n - 1) hn h4 (by omega) x hxx hx1
  have e : n - (n - 1) = 1 := by omega
  rw [e] at h0
  have h1 : dot 1 c c = c 0 * c 0 := by unfold dot; simp
  rw [h1] at h0
  have h3Sq : 3 * ((colN n : ℤ) : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 - 1) := by
    exact_mod_cast three_colN n
  have hn0 : (n : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  refine not_sq_three_mul h4 (3 * c 0 / n) ?_
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hn0 hn0)]
  linear_combination 9 * h0 + (3 * (n : ℚ)) * h3Sq

/-- **Multiples of 4, `n − 1` columns.**  If 4 divides `n`, no orthogonal Latin hypercube with `n` runs has
`n − 1` columns. -/
theorem no_saturated_of_four_dvd {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) {rows : List (List ℤ)}
    (h : OLH.IsOLH n (n - 1) rows) : False := by
  obtain ⟨x, hxx, hx1⟩ := olh_vectors h
  exact no_saturated_vec hn h4 x hxx hx1

/-- A rational solution of `p² + q² = 3(n² − 1)` gives an integer solution of
`x² + y² = 3(n² − 1)z²` with `z ≠ 0`. -/
theorem law_of_rat (n : ℕ) {p q : ℚ} (hpq : p * p + q * q = 3 * ((n : ℚ) * n - 1)) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = 3 * ((n : ℤ) * n - 1) * (z * z) := by
  refine ⟨p.num * q.den, q.num * p.den, p.den * q.den, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast p.den_ne_zero) (by exact_mod_cast q.den_ne_zero)
  · have e1 := Rat.mul_den_eq_num p
    have e2 := Rat.mul_den_eq_num q
    have hQ : ((p.num * (q.den : ℤ) * (p.num * (q.den : ℤ)) + q.num * (p.den : ℤ) * (q.num * (p.den : ℤ)) : ℤ) : ℚ)
        = ((3 * ((n : ℤ) * (n : ℤ) - 1) * ((p.den : ℤ) * (q.den : ℤ) * ((p.den : ℤ) * (q.den : ℤ))) : ℤ) : ℚ) := by
      push_cast
      rw [← e1, ← e2]
      linear_combination ((p.den : ℚ) * (q.den : ℚ)) ^ 2 * hpq
    exact_mod_cast hQ

/-- **Multiples of 4, the equation.**  If 4 divides `n` and an orthogonal Latin hypercube with `n` runs
and `n − 2` columns exists, then `x² + y² = 3(n² − 1)z²` has an integer solution with `z ≠ 0`. -/
theorem law_of_four_dvd {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) {rows : List (List ℤ)}
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = 3 * ((n : ℤ) * n - 1) * (z * z) := by
  obtain ⟨p, q, hpq⟩ := rat_sq_add_sq hn h4 h
  exact law_of_rat n hpq

end OLHCancel
