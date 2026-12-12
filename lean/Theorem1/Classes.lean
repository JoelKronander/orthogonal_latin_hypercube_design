import Theorem1.PrimeDividesNPlusOne
import Theorem1.PrimeDividesN

/-!
# Theorem 1, consequences: the classes `n ≡ 5 (mod 8)` and `n ≡ 19 (mod 24)`

These two classes follow from the table of Theorem 1, as in Section 3 of the paper.

* `n ≡ 5 (mod 8)`: then `n` is 5, 13 or 21 modulo 24.  For 13 and 21 there is no design with `n − 3`
  columns (`no_olh_plus_three`).  If `n ≡ 5 (mod 24)`, then `n ≡ 2 (mod 3)`, so some prime
  `p ≡ 2 (mod 3)` divides `n` to an odd power (`exists_prime_two_mod_three`), and
  `colsLe_prime_divides` applies.
* `n ≡ 19 (mod 24)`: then `n ≡ 7 (mod 12)`, so some prime `p ≡ 5` or `7 (mod 12)` divides `n` to an odd
  power (`exists_prime_five_seven_mod_twelve`).

The two lemmas on primes are the remark that a product of primes that are 1 modulo 3 and of squares is
1 modulo 3, and that a product of primes that are 1 or 11 modulo 12 and of squares of primes that are 5
or 7 modulo 12 is 1 or 11 modulo 12.
-/

namespace OLH

theorem pow_mod_three_one {p a : ℕ} (hp : p % 3 = 1) : p ^ a % 3 = 1 := by
  rw [Nat.pow_mod, hp, Nat.one_pow]

theorem pow_mod_three_even {p a : ℕ} (hp : p % 3 = 2) (ha : a % 2 = 0) : p ^ a % 3 = 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
  rw [Nat.pow_mod, hp, pow_mul, Nat.pow_mod]
  norm_num

/-- If `n ≡ 2 (mod 3)`, some prime `p ≡ 2 (mod 3)` divides `n` to an odd power. -/
theorem exists_prime_two_mod_three : ∀ n : ℕ, n % 3 = 2 →
    ∃ p t n₀ : ℕ, p.Prime ∧ n = p ^ (2 * t + 1) * n₀ ∧ ¬ p ∣ n₀ ∧ p % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨a, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) p hp.ne_one
    have ha : a ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hnm
      exact hm (hnm ▸ hpn)
    by_cases hgood : p % 3 = 2 ∧ a % 2 = 1
    · exact ⟨p, a / 2, m, hp, by rw [show 2 * (a / 2) + 1 = a by omega]; exact hnm, hm, hgood.1⟩
    · have hp3 : p % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpn
        omega
      have hpa : p ^ a % 3 = 1 := by
        rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
        · exact pow_mod_three_one h1
        · exact pow_mod_three_even h2 (by omega)
      have hm3 : m % 3 = 2 := by
        have h := Nat.mul_mod (p ^ a) m 3
        rw [← hnm, hn, hpa] at h
        omega
      have hmlt : m < n := by
        have h2 : 2 ≤ p ^ a :=
          le_trans hp.two_le (Nat.le_self_pow ha p)
        have hmpos : 0 < m := by omega
        rw [hnm]
        nlinarith
      obtain ⟨q, t, m₀, hq, hmq, hqm₀, hq3⟩ := ih m hmlt hm3
      refine ⟨q, t, p ^ a * m₀, hq, by rw [hnm, hmq]; ring, ?_, hq3⟩
      intro hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
        apply hm
        rw [← hqp, hmq]
        exact Dvd.intro (q ^ (2 * t) * m₀) (by ring)
      · exact hqm₀ h

theorem sq_pow_mod_twelve {c b : ℕ} (hc : c * c % 12 = 1) : c ^ (2 * b) % 12 = 1 := by
  rw [pow_mul, Nat.pow_mod, pow_two, hc, Nat.one_pow]

/-- Powers of primes that are 1 or 11 modulo 12, and even powers of primes that are 5 or 7 modulo 12,
are 1 or 11 modulo 12. -/
theorem pow_mod_twelve {p a : ℕ}
    (h : p % 12 = 1 ∨ p % 12 = 11 ∨ ((p % 12 = 5 ∨ p % 12 = 7) ∧ a % 2 = 0)) :
    p ^ a % 12 = 1 ∨ p ^ a % 12 = 11 := by
  rw [Nat.pow_mod]
  rcases h with h | h | ⟨h, ha⟩
  · left; rw [h, Nat.one_pow]
  · rw [h]
    rcases Nat.even_or_odd' a with ⟨b, hb | hb⟩
    · left; rw [hb]; exact sq_pow_mod_twelve (by norm_num)
    · right
      rw [hb, pow_succ, Nat.mul_mod, sq_pow_mod_twelve (by norm_num)]
  · left
    obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
    rcases h with h | h
    · rw [h]; exact sq_pow_mod_twelve (by norm_num)
    · rw [h]; exact sq_pow_mod_twelve (by norm_num)

/-- If `n ≡ 5` or `7 (mod 12)`, some prime `p ≡ 5` or `7 (mod 12)` divides `n` to an odd power. -/
theorem exists_prime_five_seven_mod_twelve : ∀ n : ℕ, (n % 12 = 5 ∨ n % 12 = 7) →
    ∃ p t n₀ : ℕ, p.Prime ∧ n = p ^ (2 * t + 1) * n₀ ∧ ¬ p ∣ n₀ ∧ (p % 12 = 5 ∨ p % 12 = 7) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨a, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) p hp.ne_one
    have ha : a ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hnm
      exact hm (hnm ▸ hpn)
    by_cases hgood : (p % 12 = 5 ∨ p % 12 = 7) ∧ a % 2 = 1
    · exact ⟨p, a / 2, m, hp, by rw [show 2 * (a / 2) + 1 = a by omega]; exact hnm, hm, hgood.1⟩
    · have hp2 : p % 2 ≠ 0 := by
        intro h0
        have h2 : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpn
        omega
      have hp3 : p % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpn
        omega
      have hpa : p ^ a % 12 = 1 ∨ p ^ a % 12 = 11 := by
        apply pow_mod_twelve
        omega
      have hm12 : m % 12 = 5 ∨ m % 12 = 7 := by
        have h := Nat.mul_mod (p ^ a) m 12
        rw [← hnm] at h
        have hlt : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
        rcases hpa with h1 | h1
        · rw [h1] at h; omega
        · rw [h1] at h; omega
      have hmlt : m < n := by
        have h2 : 2 ≤ p ^ a :=
          le_trans hp.two_le (Nat.le_self_pow ha p)
        have hmpos : 0 < m := by omega
        rw [hnm]
        nlinarith
      obtain ⟨q, t, m₀, hq, hmq, hqm₀, hq12⟩ := ih m hmlt hm12
      refine ⟨q, t, p ^ a * m₀, hq, by rw [hnm, hmq]; ring, ?_, hq12⟩
      intro hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
        apply hm
        rw [← hqp, hmq]
        exact Dvd.intro (q ^ (2 * t) * m₀) (by ring)
      · exact hqm₀ h

end OLH

namespace OLHCancel

/-- **Theorem 1, the class `n ≡ 5 (mod 8)`.**  No orthogonal Latin hypercube has `n` runs and `n − 2`
columns. -/
theorem no_olh_five_mod_eight_two {n : ℕ} (h8 : n % 8 = 5) (rows : List (List ℤ)) :
    ¬ OLH.IsOLH n (n - 2) rows := by
  intro h
  rcases (by omega : n % 24 = 13 ∨ n % 24 = 21 ∨ n % 24 = 5) with h24 | h24 | h24
  · obtain ⟨D, hD⟩ := OLH.exists_fewer (j := n - 3) (by omega) ⟨rows, h⟩
    exact no_olh_plus_three (Or.inl h24) D hD
  · obtain ⟨D, hD⟩ := OLH.exists_fewer (j := n - 3) (by omega) ⟨rows, h⟩
    exact no_olh_plus_three (Or.inr (Or.inr h24)) D hD
  · obtain ⟨p, t, n₀, hp, hn, hn0, hp3⟩ := OLH.exists_prime_two_mod_three n (by omega)
    have hle := OLH.colsLe_prime_divides hp hn hn0 (Or.inl ⟨by omega, hp3⟩) (n - 2) rows h
    omega

/-- **Theorem 1, the class `n ≡ 19 (mod 24)`.**  No orthogonal Latin hypercube has `n` runs and `n − 2`
columns. -/
theorem no_olh_nineteen_two {n : ℕ} (h24 : n % 24 = 19) (rows : List (List ℤ)) :
    ¬ OLH.IsOLH n (n - 2) rows := by
  intro h
  obtain ⟨p, t, n₀, hp, hn, hn0, hp12⟩ := OLH.exists_prime_five_seven_mod_twelve n (by omega)
  have hle := OLH.colsLe_prime_divides hp hn hn0 (Or.inr ⟨by omega, hp12⟩) (n - 2) rows h
  omega

end OLHCancel
