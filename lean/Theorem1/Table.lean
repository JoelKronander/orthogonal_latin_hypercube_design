import Mathlib.Tactic.IntervalCases
import Theorem1.ClassesMod24

/-!
# Theorem 1, the cell `M ∈ Σ₂` of the table

Theorem 1 of the paper is a table.  Its cell for `n ≡ 1 (mod 4)` and `n − 3` columns says: if a design
with `n − 3` columns exists, then `M = (n + 1) / gcd(n + 1, 3)` is a sum of two squares.

This is the general form behind the classes `n ≡ 13, 17, 21 (mod 24)`.  If `M` is not a sum of two
squares, some prime `q ≡ 3 (mod 4)` divides `M` to an odd power (the theorem on sums of two squares,
`OLH.sq_add_sq_iff_even`).  The squared length of a column is `S = M C` with `C` a divisor of `n (n − 1)`,
so `q` divides `n + 1`, and it divides `S` to the same odd power.  `OLHCancel.no_rep_prime` then excludes
the equation `Y² + S (X₁² + X₂²) = n W²` of `OLHCancel.rep_three_cols`.
-/

namespace OLH

/-- A positive integer that is not a sum of two squares is divisible to an odd power by some prime
`q ≡ 3 (mod 4)`. -/
theorem exists_prime_of_not_sq_add_sq {M : ℕ} (hM0 : M ≠ 0) (h : ¬ ∃ a b : ℕ, M = a ^ 2 + b ^ 2) :
    ∃ q e w : ℕ, q.Prime ∧ q % 4 = 3 ∧ M = q ^ (2 * e + 1) * w ∧ ¬ q ∣ w := by
  rw [sq_add_sq_iff_even] at h
  obtain ⟨q, hq, hq4, hodd⟩ : ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ ¬ Even (multiplicity q M) := by
    by_contra hcon
    apply h
    intro q hq hq4
    by_contra hne
    exact hcon ⟨q, hq, hq4, hne⟩
  obtain ⟨a, w, hw, hMw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM0 q hq.ne_one
  have hmult : multiplicity q M = a := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [hMw]; exact Dvd.intro _ rfl
    · rw [hMw, pow_succ]
      intro hd
      exact hw ((Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp hd)
  rw [hmult] at hodd
  have ha : a % 2 = 1 := by
    rcases Nat.even_or_odd a with he | ho
    · exact absurd he hodd
    · exact Nat.odd_iff.mp ho
  refine ⟨q, a / 2, w, hq, hq4, ?_, hw⟩
  have e2 : 2 * (a / 2) + 1 = a := by omega
  rw [e2]
  exact hMw

end OLH

namespace OLHCancel

open OLHDist

/-- The squared length of a column is `M C`, where `M = (n + 1) / gcd(n + 1, 3)` and `C` is a product
of a divisor of `n` and a divisor of `n − 1`. -/
theorem colN_eq_M_mul (n : ℕ) :
    ∃ d₁ c₁ d₂ c₂ : ℤ, d₁ * c₁ = (n : ℤ) ∧ d₂ * c₂ = (n : ℤ) - 1 ∧
      colN n = (((n + 1) / Nat.gcd (n + 1) 3 : ℕ) : ℤ) * (d₁ * d₂) := by
  have h3 := three_colN n
  have hg : Nat.gcd (n + 1) 3 ∣ n + 1 := Nat.gcd_dvd_left _ _
  have hMg : (n + 1) / Nat.gcd (n + 1) 3 * Nat.gcd (n + 1) 3 = n + 1 := Nat.div_mul_cancel hg
  rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right (n + 1) 3) with hg1 | hg3
  · -- 3 does not divide n + 1, so it divides n or n - 1
    rw [hg1, mul_one] at hMg
    have hmod : (n + 1) % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ n + 1 := Nat.dvd_of_mod_eq_zero h0
      have := Nat.gcd_eq_right h3d
      omega
    have hMz : (((n + 1) / Nat.gcd (n + 1) 3 : ℕ) : ℤ) = (n : ℤ) + 1 := by
      rw [hg1]; push_cast; simp
    rw [hMz]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1) with h0 | h1
    · obtain ⟨c, hc⟩ : ∃ c, n = 3 * c := ⟨n / 3, by omega⟩
      have hcz : (n : ℤ) = 3 * (c : ℤ) := by exact_mod_cast hc
      refine ⟨(c : ℤ), 3, (n : ℤ) - 1, 1, by rw [hcz]; ring, by ring, ?_⟩
      apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]
      linear_combination ((n : ℤ) ^ 2 - 1) * hcz
    · obtain ⟨c, hc⟩ : ∃ c, n = 3 * c + 1 := ⟨n / 3, by omega⟩
      have hcz : (n : ℤ) - 1 = 3 * (c : ℤ) := by rw [hc]; push_cast; ring
      refine ⟨(n : ℤ), 1, (c : ℤ), 3, by ring, by rw [hcz]; ring, ?_⟩
      apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]
      linear_combination (n : ℤ) * ((n : ℤ) + 1) * hcz
  · -- 3 divides n + 1
    rw [hg3] at hMg
    have hMz : (n : ℤ) + 1 = (((n + 1) / Nat.gcd (n + 1) 3 : ℕ) : ℤ) * 3 := by
      rw [hg3]; exact_mod_cast hMg.symm
    refine ⟨(n : ℤ), 1, (n : ℤ) - 1, 1, by ring, by ring, ?_⟩
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    rw [h3]
    linear_combination (n : ℤ) * ((n : ℤ) - 1) * hMz

/-- **Theorem 1, the cell `M ∈ Σ₂`.**  Let `n ≡ 1 (mod 4)`.  If `M = (n + 1) / gcd(n + 1, 3)` is not a
sum of two squares, no orthogonal Latin hypercube has `n` runs and `n − 3` columns. -/
theorem no_olh_three_of_not_sq_add_sq {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n)
    (hM : ¬ ∃ a b : ℕ, (n + 1) / Nat.gcd (n + 1) 3 = a ^ 2 + b ^ 2)
    (rows : List (List ℤ)) : ¬ OLH.IsOLH n (n - 3) rows := by
  have hg : Nat.gcd (n + 1) 3 ∣ n + 1 := Nat.gcd_dvd_left _ _
  have hMg : (n + 1) / Nat.gcd (n + 1) 3 * Nat.gcd (n + 1) 3 = n + 1 := Nat.div_mul_cancel hg
  have hM0 : (n + 1) / Nat.gcd (n + 1) 3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hMg
    omega
  obtain ⟨q, e, w, hq, hq4, hMe, hw⟩ := OLH.exists_prime_of_not_sq_add_sq hM0 hM
  have hqM : q ∣ (n + 1) / Nat.gcd (n + 1) 3 := by
    rw [hMe, pow_succ]
    exact Dvd.intro_left (q ^ (2 * e) * w) (by ring)
  have hqn : (q : ℤ) ∣ (n : ℤ) + 1 := by
    have hd : q ∣ n + 1 := by rw [← hMg]; exact Dvd.dvd.mul_right hqM _
    exact_mod_cast hd
  obtain ⟨d₁, c₁, d₂, c₂, hd₁, hd₂, hC⟩ := colN_eq_M_mul n
  obtain ⟨_, nn, nm⟩ := not_dvd_aux hq hq4 hqn
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hSq : colN n = (q : ℤ) ^ (2 * e + 1) * ((w : ℤ) * (d₁ * d₂)) := by
    rw [hC, hMe]; push_cast; ring
  have hT : ¬ (q : ℤ) ∣ (w : ℤ) * (d₁ * d₂) := by
    intro hd
    rcases hprime.dvd_or_dvd hd with h1 | h1
    · exact hw (by exact_mod_cast h1)
    · rcases hprime.dvd_or_dvd h1 with h1 | h1
      · exact nn d₁ c₁ hd₁ h1
      · exact nm d₂ c₂ hd₂ h1
  intro h
  obtain ⟨X1, X2, Y, W, hW, hrep⟩ := rep_three_cols h4 hn5 rows h
  rw [hSq] at hrep
  exact no_rep_prime hq hq4 hqn hT e X1 X2 Y W hW hrep

end OLHCancel
