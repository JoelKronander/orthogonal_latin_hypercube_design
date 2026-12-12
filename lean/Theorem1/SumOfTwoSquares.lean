import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Theorem1.FourDividesN

/-!
# Theorem 1, multiples of 4: sums of two squares

`Theorem1/Cancellation.lean` gives, for 4 dividing `n` and a design with `n − 2` columns, an integer
solution of `x² + y² = 3(n² − 1)z²` with `z ≠ 0`.  Mathlib has the theorem on sums of two squares
(`Nat.eq_sq_add_sq_iff`): a natural number is a sum of two squares exactly when every prime
`q ≡ 3 (mod 4)` divides it to an even power.  With it:

* `sq_add_sq_iff_even`, `law_iff_sq_add_sq`: for `N > 0` the following are equivalent: `N` is a sum of
  two squares; every prime `q ≡ 3 (mod 4)` divides `N` to an even power; `x² + y² = N z²` has an
  integer solution with `z ≠ 0`.
* `sq_add_sq_of_four_dvd`, `no_olh_of_not_sq_add_sq`: the cell of Theorem 1, `3(n² − 1)` is a sum of two
  squares.
* `exists_prime_three_mod_four`: a number `≡ 3 (mod 4)` is divisible to an odd power by a prime
  `≡ 3 (mod 4)`.

-/

namespace OLH

/-- The theorem on sums of two squares, with all primes instead of the prime factors. -/
theorem sq_add_sq_iff_even (N : ℕ) :
    (∃ a b : ℕ, N = a ^ 2 + b ^ 2) ↔
      ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (multiplicity q N) := by
  rw [Nat.eq_sq_add_sq_iff]
  simp only [Nat.padicValNat_def]
  constructor
  · intro h q hq h3
    by_cases hmem : q ∈ N.primeFactors
    · exact h q hmem h3
    · have hz : multiplicity q N = 0 := by
        by_cases hN : N = 0
        · rw [hN]; exact multiplicity_zero_right q
        · apply multiplicity_eq_zero_of_not_dvd
          intro hd
          exact hmem (Nat.mem_primeFactors.mpr ⟨hq, hd, hN⟩)
      rw [hz]
      exact Even.zero
  · intro h q hmem h3
    exact h q (Nat.prime_of_mem_primeFactors hmem) h3

/-- If `x² + y² = N z²` with `z ≠ 0`, then `N` is a sum of two squares. -/
theorem sq_add_sq_of_law {N : ℕ} (hN : 0 < N) {x y z : ℤ} (hz : z ≠ 0)
    (h : x * x + y * y = (N : ℤ) * (z * z)) : ∃ a b : ℕ, N = a ^ 2 + b ^ 2 := by
  rw [sq_add_sq_iff_even]
  intro q hq h3
  have : Fact q.Prime := ⟨hq⟩
  have hnat : N * z.natAbs ^ 2 = x.natAbs ^ 2 + y.natAbs ^ 2 := by
    zify
    rw [sq_abs, sq_abs, sq_abs]
    linarith
  have hZ : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hev : Even (multiplicity q (N * z.natAbs ^ 2)) :=
    (sq_add_sq_iff_even (N * z.natAbs ^ 2)).mp ⟨x.natAbs, y.natAbs, hnat⟩ q hq h3
  rw [Nat.multiplicity_mul (by omega) (pow_ne_zero 2 hZ), Nat.multiplicity_pow] at hev
  exact (Nat.even_add.mp hev).mpr (even_two_mul _)

/-- For `N > 0` the equation `x² + y² = N z²` has an integer
solution with `z ≠ 0` exactly when `N` is a sum of two squares. -/
theorem law_iff_sq_add_sq (N : ℕ) (hN : 0 < N) :
    (∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = (N : ℤ) * (z * z)) ↔ ∃ a b : ℕ, N = a ^ 2 + b ^ 2 := by
  constructor
  · rintro ⟨x, y, z, hz, h⟩
    exact sq_add_sq_of_law hN hz h
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b, 1, one_ne_zero, ?_⟩
    rw [hab]
    push_cast
    ring

/-! ## The cell of Theorem 1 -/

theorem cast_law (n : ℕ) (hn : 0 < n) :
    ((3 * (n * n - 1) : ℕ) : ℤ) = 3 * ((n : ℤ) * n - 1) := by
  have h1 : 1 ≤ n * n := Nat.mul_pos hn hn
  push_cast [Nat.cast_sub h1]
  ring

/-- **Theorem 1, `n ≡ 0 (mod 4)` and `n − 2` columns.**  If 4 divides `n` and an orthogonal Latin hypercube with `n`
runs and `n - 2` columns exists, then `3 (n² - 1)` is a sum of two squares. -/
theorem sq_add_sq_of_four_dvd (n : ℕ) (hn : 0 < n) (h4 : n % 4 = 0) (rows : List (List ℤ))
    (h : IsOLH n (n - 2) rows) : ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2 := by
  have hN : 0 < 3 * (n * n - 1) := by
    have : 16 ≤ n * n := Nat.mul_le_mul (by omega : 4 ≤ n) (by omega : 4 ≤ n)
    omega
  obtain ⟨x, y, z, hz, hxy⟩ := OLHCancel.law_of_four_dvd (by omega : 4 ≤ n) h4 h
  rw [← cast_law n hn] at hxy
  exact sq_add_sq_of_law hN hz hxy

/-- The same cell, read the other way.  If 4 divides `n` and `3 (n² - 1)` is not a sum of two squares,
there is no design with `n - 2` columns. -/
theorem no_olh_of_not_sq_add_sq (n : ℕ) (hn : 0 < n) (h4 : n % 4 = 0)
    (hns : ¬ ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2) :
    ¬ ∃ D : List (List ℤ), IsOLH n (n - 2) D :=
  fun ⟨D, h⟩ => hns (sq_add_sq_of_four_dvd n hn h4 D h)

end OLH

namespace OLHForms

/-! ## A prime `≡ 3 (mod 4)` to an odd power -/

theorem pow_mod_four_one {q a : ℕ} (hq : q % 4 = 1 ∨ (q % 4 = 3 ∧ a % 2 = 0)) :
    q ^ a % 4 = 1 := by
  rcases hq with h | ⟨h, ha⟩
  · rw [Nat.pow_mod, h, one_pow]
    norm_num
  · obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
    have h2 : q ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod, h]
    rw [pow_mul, Nat.pow_mod, h2, one_pow]
    norm_num

/-- A number `≡ 3 (mod 4)` is divisible to an odd power by a prime `≡ 3 (mod 4)`. -/
theorem exists_prime_three_mod_four : ∀ Q : ℕ, Q % 4 = 3 →
    ∃ q e w : ℕ, q.Prime ∧ q % 4 = 3 ∧ Q = q ^ (2 * e + 1) * w ∧ ¬ q ∣ w := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    intro hQ
    have hQ1 : Q ≠ 1 := by omega
    have hQ0 : Q ≠ 0 := by omega
    have hq := Nat.minFac_prime hQ1
    have hqd := Nat.minFac_dvd Q
    obtain ⟨a, w, hw, hQw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hQ0 Q.minFac hq.ne_one
    have ha : a ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hQw
      rw [← hQw] at hw
      exact hw hqd
    have hq2 : Q.minFac % 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | h2
      · exfalso
        rw [h2] at hqd
        omega
      · exact h2
    by_cases hgood : Q.minFac % 4 = 3 ∧ a % 2 = 1
    · refine ⟨Q.minFac, a / 2, w, hq, hgood.1, ?_, hw⟩
      have : 2 * (a / 2) + 1 = a := by omega
      rw [this]
      exact hQw
    · have hpow : Q.minFac ^ a % 4 = 1 := pow_mod_four_one (by omega)
      have hw4 : w % 4 = 3 := by
        have h1 : Q % 4 = (Q.minFac ^ a % 4) * (w % 4) % 4 := by
          conv_lhs => rw [hQw]
          exact Nat.mul_mod _ _ _
        rw [hpow, one_mul] at h1
        omega
      have hwlt : w < Q := by
        have h2 : 2 ≤ Q.minFac ^ a := le_trans hq.two_le (Nat.le_self_pow ha _)
        have hw0 : 0 < w := by omega
        calc w < 2 * w := by omega
          _ ≤ Q.minFac ^ a * w := Nat.mul_le_mul_right w h2
          _ = Q := hQw.symm
      obtain ⟨r, e, w', hr, hr4, hwe, hrw'⟩ := ih w hwlt hw4
      have hrq : r ≠ Q.minFac := by
        intro h
        apply hw
        rw [← h, hwe]
        exact dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) w'
      refine ⟨r, e, Q.minFac ^ a * w', hr, hr4, ?_, ?_⟩
      · conv_lhs => rw [hQw, hwe]
        ring
      · intro hdiv
        rcases (Nat.Prime.dvd_mul hr).mp hdiv with h1 | h1
        · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h1))
        · exact hrw' h1

end OLHForms
