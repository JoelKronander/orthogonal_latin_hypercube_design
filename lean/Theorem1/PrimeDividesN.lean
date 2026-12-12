import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Theorem1.Parity

/-!
# Theorem 1, the middle row for odd `n`: a prime that divides `n` to an odd power

Let `n` be odd and let a prime `p` divide `n` to an odd power.  If `n ≡ 1 (mod 4)` and `p ≡ 2 (mod 3)`, or
`n ≡ 3 (mod 4)` and `p ≡ 5` or `7 (mod 12)`, no orthogonal Latin hypercube has `n` runs and `n − 2` columns
(`colsLe_prime_divides`).  The proofs are those of Section 3 of the paper.

* `n ≡ 1 (mod 4)`: `Y² + S X² = n W²` (`rep_two_cols`) gives `(3Y)² = n ((3W)² − N X²)` with
  `N = 3(n² − 1)`.  Since `N ≡ −3` is not a square modulo `p`, the prime `p` divides `(3W)² − N X²` to an
  even power (`parity_test`), so it divides the right side to an odd power and the left side to an even
  power (`colsLe_one_mod_four_prime`).
* `n ≡ 3 (mod 4)`: two orthogonal vectors of squared lengths `n W²` and `S W²` (`orth_pair`) are excluded
  by the argument with three vectors of a plane (`no_pair_of_prime`), because `−N ≡ 3` is not a square
  modulo `p` (`colsLe_three_mod_four_prime`).

That `−3` and `3` are not squares modulo `p` is the law of quadratic reciprocity
(`legendreSym_neg_three`, `legendreSym_three`).
-/

open Finset

namespace OLH

open OLHDist OLHCancel

/-- **The case `n ≡ 1 (mod 4)`.**  If a prime `p ≥ 5` divides `n` to an odd power, `n = p^(2t+1) n₀` with
`p ∤ n₀`, and `−3` is not a square modulo `p` (stated as: `p ∣ 3a² + b²` only if `p ∣ a` and `p ∣ b`), then
`k*(n) ≤ n − 3`. -/
theorem colsLe_one_mod_four_prime {n p t n₀ : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n)
    (hp : p.Prime) (_hp5 : 5 ≤ p)
    (hnsq : ∀ a b : ℤ, (p : ℤ) ∣ 3 * (a * a) + b * b → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)
    (hn : n = p ^ (2 * t + 1) * n₀) (hn0 : ¬ p ∣ n₀) : ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 3 + 1 = n - 2 := by omega
  rw [e1] at hD
  obtain ⟨X, Y, W, hW, hrep⟩ := rep_two_cols h4 hn5 D hD
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have h3S := three_colN n
  have hnZ : (n : ℤ) = (p : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) := by exact_mod_cast hn
  have hn0Z : ¬ (p : ℤ) ∣ (n₀ : ℤ) := by exact_mod_cast hn0
  have hpn : (p : ℤ) ∣ (n : ℤ) := ⟨(p : ℤ) ^ (2 * t) * (n₀ : ℤ), by rw [hnZ]; ring⟩
  -- `N = 3(n² − 1)` is not a square modulo `p`
  have hu : ∀ a b : ℤ, (p : ℤ) ∣ a * a - 3 * ((n : ℤ) * n - 1) * (b * b) →
      (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
    intro a b hab
    have h' : (p : ℤ) ∣ 3 * (b * b) + a * a := by
      obtain ⟨k1, hk1⟩ := hab
      obtain ⟨k2, hk2⟩ := hpn
      exact ⟨k1 + 3 * k2 * n * (b * b), by linear_combination hk1 + (3 * (n : ℤ) * (b * b)) * hk2⟩
    exact (hnsq b a h').symm
  obtain ⟨m2, hm2, hm2'⟩ := parity_test hp hu _ (3 * W) X rfl
    (Or.inl (mul_ne_zero (by norm_num) hW))
  -- `(3Y)² = n ((3W)² − N X²)`
  have hL : (3 * Y) * (3 * Y) = (p : ℤ) ^ (2 * t + 1) * (n₀ : ℤ)
      * ((3 * W) * (3 * W) - 3 * ((n : ℤ) * n - 1) * (X * X)) := by
    linear_combination 9 * hrep - (3 * (X * X)) * h3S
      + ((3 * W) * (3 * W) - 3 * ((n : ℤ) * n - 1) * (X * X)) * hnZ
  have hY : 3 * Y ≠ 0 := by
    intro h0
    rw [h0] at hL
    have hn₀0 : (n₀ : ℤ) ≠ 0 := by intro h; exact hn0Z (by rw [h]; exact dvd_zero _)
    have hL0 : (3 * W) * (3 * W) - 3 * ((n : ℤ) * n - 1) * (X * X) = 0 := by
      have h1 := mul_ne_zero (pow_ne_zero (2 * t + 1) hp0) hn₀0
      rcases mul_eq_zero.mp (by rw [← hL]; ring :
        (p : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) * ((3 * W) * (3 * W) - 3 * ((n : ℤ) * n - 1) * (X * X)) = 0)
        with h | h
      · exact absurd h h1
      · exact h
    exact hm2' (by rw [hL0]; exact dvd_zero _)
  obtain ⟨m1, hm1, hm1'⟩ := sq_even_val hp hY
  exact odd_even_clash hp hm1 hm1' hm2 hm2' hn0Z hL

/-- **The case `n ≡ 3 (mod 4)`.**  If a prime `p ≥ 5` divides `n` to an odd power, `n = p^(2t+1) n₀` with
`p ∤ n₀`, and `3` is not a square modulo `p` (stated as: `p ∣ 3a² − b²` only if `p ∣ a` and `p ∣ b`), then
`k*(n) ≤ n − 3`. -/
theorem colsLe_three_mod_four_prime {n p t n₀ : ℕ} (h4 : n % 4 = 3)
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnsq3 : ∀ a b : ℤ, (p : ℤ) ∣ 3 * (a * a) - b * b → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)
    (hn : n = p ^ (2 * t + 1) * n₀) (hn0 : ¬ p ∣ n₀) : ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 3 + 1 = n - 2 := by omega
  rw [e1] at hD
  obtain ⟨G0, G1, G2, H0, H1, H2, W, hW, hG, hH, hGH⟩ := orth_pair h4 D hD
  have h3S := three_colN n
  exact no_pair_of_prime hp hp5 hnsq3 (n := (n : ℤ)) (n₀ := (n₀ : ℤ)) (S := colN n) (t := t)
    (by exact_mod_cast hn) (by exact_mod_cast hn0) (by linear_combination h3S)
    G0 G1 G2 H0 H1 H2 W hW hG hH hGH

/-! ## The primes of the last case: `−3` or `3` is not a square modulo `p` -/

/-- Modulo 3, the number 2 is not a square. -/
theorem two_not_square_mod_three : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by
  rintro ⟨r, hr⟩
  exact (by decide : ∀ r : ZMod 3, ((2 : ℕ) : ZMod 3) ≠ r * r) r hr

/-- Modulo 3, the number 1 is a square. -/
theorem one_square_mod_three : IsSquare ((1 : ℕ) : ZMod 3) := ⟨1, by decide⟩

/-- `3` is not a square modulo a prime `p ≡ 5` or `7 (mod 12)` (quadratic reciprocity). -/
theorem legendreSym_three {p : ℕ} [Fact p.Prime] (h : p % 12 = 5 ∨ p % 12 = 7) :
    legendreSym p 3 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 := two_not_square_mod_three
  have h1 := one_square_mod_three
  have hc : legendreSym p 3 = legendreSym p ((3 : ℕ) : ℤ) := rfl
  rw [hc, legendreSym.eq_neg_one_iff' p]
  rcases h with h | h
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) (by omega) (by norm_num),
      ← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
    exact h2
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) (by omega) (by norm_num)
        (by omega), ← ZMod.natCast_mod p 3, show p % 3 = 1 by omega, not_not]
    exact h1

/-- `−3` is not a square modulo an odd prime `p ≡ 2 (mod 3)` (quadratic reciprocity). -/
theorem legendreSym_neg_three {p : ℕ} [Fact p.Prime] (h2 : p % 2 = 1) (h3 : p % 3 = 2) :
    legendreSym p (-3) = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : p ≠ 2 := by omega
  have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
    rw [← legendreSym.mul]; norm_num
  rw [hmul, legendreSym.at_neg_one hp2]
  rcases (by omega : p % 12 = 5 ∨ p % 12 = 11) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four (by omega), legendreSym_three (Or.inl h)]; norm_num
  · have h3sq : legendreSym p 3 = 1 := by
      have hc : legendreSym p 3 = legendreSym p ((3 : ℕ) : ℤ) := rfl
      rw [hc, legendreSym.eq_one_iff' p (ZMod.prime_ne_zero p 3 (by omega)),
        ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) (by omega) (by norm_num)
          (by omega), ← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
      exact two_not_square_mod_three
    rw [ZMod.χ₄_nat_three_mod_four (by omega), h3sq]; norm_num

/-- **Theorem 1, the two cells with a prime `p`.**  Let a prime `p` divide `n` to an odd power, `n = p^(2t+1) n₀` with
`p ∤ n₀`.  If `n ≡ 1 (mod 4)` and `p ≡ 2 (mod 3)`, or `n ≡ 3 (mod 4)` and `p ≡ 5` or `7 (mod 12)`, then
`k*(n) ≤ n − 3`. -/
theorem colsLe_prime_divides {n p t n₀ : ℕ} (hp : p.Prime) (hn : n = p ^ (2 * t + 1) * n₀)
    (hn0 : ¬ p ∣ n₀)
    (h : (n % 4 = 1 ∧ p % 3 = 2) ∨ (n % 4 = 3 ∧ (p % 12 = 5 ∨ p % 12 = 7))) : ColsLe n (n - 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hswap : ∀ {c : ℤ}, legendreSym p c = -1 → ∀ a b : ℤ, (p : ℤ) ∣ b ^ 2 - c * a ^ 2 →
      (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b :=
    fun hl _ _ hab => (legendreSym.prime_dvd_of_eq_neg_one hl hab).symm
  rcases h with ⟨h4, h3⟩ | ⟨h4, h12⟩
  · have hpn : p ∣ n := ⟨p ^ (2 * t) * n₀, by rw [hn]; ring⟩
    have hp2 : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | h2
      · rw [h2] at hpn; omega
      · exact h2
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hn5 : 5 ≤ n := by have := Nat.le_of_dvd (by omega) hpn; omega
    refine colsLe_one_mod_four_prime h4 hn5 hp hp5 (fun a b hab => ?_) hn hn0
    refine hswap (legendreSym_neg_three hp2 h3) a b ?_
    obtain ⟨c, hc⟩ := hab
    exact ⟨c, by linear_combination hc⟩
  · have hp5 : 5 ≤ p := by omega
    refine colsLe_three_mod_four_prime h4 hp hp5 (fun a b hab => ?_) hn hn0
    refine hswap (legendreSym_three h12) a b ?_
    obtain ⟨c, hc⟩ := hab
    exact ⟨-c, by linear_combination -hc⟩

end OLH
