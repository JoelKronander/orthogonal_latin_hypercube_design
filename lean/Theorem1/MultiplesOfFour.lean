import Theorem1.SumOfTwoSquares

/-!
# Multiples of 4: a prime that excludes `n − 2` columns

For `n` divisible by 4, a design with `n − 2` columns needs `3(n² − 1)` to be a sum of two squares
(`sq_add_sq_of_four_dvd`).  So a prime `q ≡ 3 (mod 4)` that divides `3(n² − 1)` to an odd power
excludes it:

* `no_olh_of_prime_odd_power`: there is no OLH(n, n − 2) if such a prime exists;
* `no_olh_zero_or_eight_mod_twelve`: there is no OLH(n, n − 2) for `n ≡ 0` or `8 (mod 12)`; the prime
  is 3 for `n ≡ 0`, and a prime factor of `n − 1` for `n ≡ 8`.
-/

namespace OLHForms

/-- **Multiples of 4, one prime.** Let `n` be divisible by 4. If a prime `q ≡ 3 (mod 4)`
divides `3 (n² - 1)` to an odd power, then no OLH(n, n - 2) exists. -/
theorem no_olh_of_prime_odd_power {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) {q e w : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) (hN : 3 * (n * n - 1) = q ^ (2 * e + 1) * w)
    (hw : ¬ q ∣ w) (rows : List (List Int)) : ¬ OLH.IsOLH n (n - 2) rows := by
  intro h
  have hev := (OLH.sq_add_sq_iff_even _).mp (OLH.sq_add_sq_of_four_dvd n (by omega) h4 rows h) q hq hq4
  have hval : multiplicity q (3 * (n * n - 1)) = 2 * e + 1 := by
    rw [hN]
    apply multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl)
    rw [pow_succ]
    intro hd
    exact hw (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos (2 * e + 1)) hd)
  rw [hval] at hev
  exact absurd hev (by simp)

/-- **Multiples of 4, the classes modulo 12.** No OLH(n, n - 2) for `n ≡ 0` or `8 (mod 12)`. -/
theorem no_olh_zero_or_eight_mod_twelve {n : ℕ} (hn : 4 ≤ n)
    (h12 : n % 12 = 0 ∨ n % 12 = 8) (rows : List (List Int)) :
    ¬ OLH.IsOLH n (n - 2) rows := by
  rcases h12 with h12 | h12
  · -- `q = 3` divides `3 (n² - 1)` exactly once
    obtain ⟨t, rfl⟩ : ∃ t, n = 12 * t := ⟨n / 12, by omega⟩
    have h1 : 1 ≤ 12 * t * (12 * t) := Nat.mul_pos (by omega) (by omega)
    refine no_olh_of_prime_odd_power (q := 3) (e := 0) (w := 12 * t * (12 * t) - 1) hn
      (by omega) Nat.prime_three (by norm_num) (by ring) ?_ rows
    intro h3
    obtain ⟨c, hc⟩ := h3
    have h2 : 12 * t * (12 * t) = 3 * (48 * t * t) := by ring
    omega
  · -- a prime `q ≡ 3 (mod 4)` divides `n - 1` to an odd power
    obtain ⟨m, rfl⟩ : ∃ m, n = (12 * m + 7) + 1 := ⟨(n - 8) / 12, by omega⟩
    obtain ⟨q, e, w, hq, hq4, hQ, hw⟩ := exists_prime_three_mod_four (12 * m + 7) (by omega)
    have hqd : q ∣ 12 * m + 7 := by
      rw [hQ]; exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) w
    have hq3 : ¬ q ∣ 3 := by
      intro h1
      have h2 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h1
      rw [h2] at hqd
      omega
    have hq2 : ¬ q ∣ 2 := by
      intro h1
      have h2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1
      omega
    have hqn1 : ¬ q ∣ 12 * m + 7 + 2 := fun h1 => hq2 ((Nat.dvd_add_right hqd).mp h1)
    refine no_olh_of_prime_odd_power (q := q) (e := e) (w := 3 * w * (12 * m + 7 + 2)) hn
      (by omega) hq hq4 ?_ ?_ rows
    · have h1 : (12 * m + 7 + 1) * (12 * m + 7 + 1) - 1 = (12 * m + 7) * (12 * m + 7 + 2) := by
        have h2 : (12 * m + 7 + 1) * (12 * m + 7 + 1) = (12 * m + 7) * (12 * m + 7 + 2) + 1 := by
          ring
        omega
      have h3 : (12 * m + 7) * (12 * m + 7 + 2) = q ^ (2 * e + 1) * w * (12 * m + 7 + 2) := by
        rw [← hQ]
      rw [h1, h3]
      ring
    · intro h1
      rcases (Nat.Prime.dvd_mul hq).mp h1 with h1 | h1
      · rcases (Nat.Prime.dvd_mul hq).mp h1 with h1 | h1
        · exact hq3 h1
        · exact hw h1
      · exact hqn1 h1

end OLHForms
