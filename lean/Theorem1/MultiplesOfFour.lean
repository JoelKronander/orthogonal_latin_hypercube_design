import Theorem1.OddRunSizes

/-!
# Theorem 1 (a): a prime that excludes `n − 2` columns

For `n` divisible by 4 and `k = n − 2`, the quantity `R_p` of Proposition 5 is `(S, −1)_p`, and
`9S = n² · 3(n² − 1)`.  So a prime `q ≡ 3 (mod 4)` that divides `3(n² − 1)` to an odd power gives
`R_q = −1` (`Rp_four_dvd`):

* `no_olh_of_prime_odd_power`: there is no OLH(n, n − 2) if such a prime exists;
* `no_olh_zero_or_eight_mod_twelve`: there is no OLH(n, n − 2) for `n ≡ 0` or `8 (mod 12)`; the prime
  is 3.
-/

open OLHHasse

namespace OLHForms

/-- For `n` divisible by 4: if `n² · 3 (n² - 1) = q^(2e+1) w n²` with `q ≡ 3 (mod 4)` prime and
`q ∤ w`, then `R_q = -1` for `n - 2` columns. -/
theorem Rp_four_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0)
    (hp4 : p % 4 = 3) {e : ℕ} {w : ℤ}
    (hN : 3 * ((n : ℤ) * (n : ℤ) - 1) = (p : ℤ) ^ (2 * e + 1) * w) (hw : ¬ (p : ℤ) ∣ w) :
    Rp p n (n - 2) = -1 := by
  have hp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero _)
  have hS0 : OLHDist.colN n ≠ 0 := ne_of_gt (OLHDist.colN_pos n (by omega))
  have hm0 : (-1 : ℤ) ≠ 0 := by norm_num
  have h3 := OLHDist.three_colN n
  -- `S n · 3² = (q w) · (q^e n)²`
  have e1 : OLHDist.colN n * (n : ℤ) * (3 * 3) =
      (p : ℤ) * w * (((p : ℤ) ^ e * (n : ℤ)) * ((p : ℤ) ^ e * (n : ℤ))) := by
    have e2 : (p : ℤ) ^ (2 * e + 1) = (p : ℤ) * ((p : ℤ) ^ e * (p : ℤ) ^ e) := by ring
    rw [e2] at hN
    linear_combination (3 * (n : ℤ)) * h3 + ((n : ℤ) * (n : ℤ)) * hN
  rw [Rp_eq p n (n - 2) (by omega), ite_eq_right (by omega), ite_eq_left (by omega), mul_one,
    ← hZ_mul_left hS0 hn0 hm0,
    ← hZ_mul_sq_left (mul_ne_zero hS0 hn0) hm0 (by norm_num : (3 : ℤ) ≠ 0), e1,
    hZ_mul_sq_left (mul_ne_zero hp0 hw0) hm0 (mul_ne_zero (pow_ne_zero e hp0) hn0),
    hZ_mul_left hp0 hw0 hm0, hZ_odd_units hp2 hw not_dvd_neg_one, mul_one,
    hZ_symm hp0 hm0]
  exact hZ_neg_one_prime hp4 (by norm_num)

/-- **Theorem 1 (a), one prime.** Let `n` be divisible by 4. If a prime `q ≡ 3 (mod 4)`
divides `3 (n² - 1)` to an odd power, then no OLH(n, n - 2) exists. -/
theorem no_olh_of_prime_odd_power {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) {q e w : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) (hN : 3 * (n * n - 1) = q ^ (2 * e + 1) * w)
    (hw : ¬ q ∣ w) (rows : List (List Int)) : ¬ OLH.IsOLH n (n - 2) rows := by
  have : Fact q.Prime := ⟨hq⟩
  have hN' : 3 * ((n : ℤ) * (n : ℤ) - 1) = (q : ℤ) ^ (2 * e + 1) * (w : ℤ) := by
    have h1 : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega)
    have h2 : ((3 * (n * n - 1) : ℕ) : ℤ) = ((q ^ (2 * e + 1) * w : ℕ) : ℤ) := by rw [hN]
    rw [Nat.cast_mul, Nat.cast_sub h1] at h2
    push_cast at h2
    exact h2
  have r1 := Rp_four_dvd (p := q) hn h4 hq4 hN' (not_dvd_cast hw)
  intro h
  have h1 := ((hasse_condition h (by omega)).2 q).2.1 (by omega)
  rw [r1] at h1
  exact absurd h1 (by norm_num)

/-- **Theorem 1 (a), last statement.** No OLH(n, n - 2) for `n ≡ 0` or `8 (mod 12)`. -/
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
