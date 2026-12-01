import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Theorem1.SumOfTwoSquares

/-!
# The condition of Theorem 1 (a) in its three forms

Mathlib has the theorem on sums of two squares (`Nat.eq_sq_add_sq_iff`): a natural number is a sum of two
squares exactly when every prime `q ≡ 3 (mod 4)` divides it to an even power.  With it:

* `sq_add_sq_iff_even`, `law_iff_sq_add_sq`: for `N > 0` the following are equivalent: `N` is a sum of
  two squares; every prime `q ≡ 3 (mod 4)` divides `N` to an even power; `x² + y² = N z²` has an
  integer solution with `z ≠ 0`.
* `sq_add_sq_of_four_dvd`, `no_olh_of_not_sq_add_sq`: Theorem 1 (a) for a design given as a list of
  rows.
* `law_iff_twelve`: for `n = 12m + 4` the condition holds exactly when `4m + 1` and `12m + 5` are both
  sums of two squares (remark in Section 3).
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

/-! ## Theorem 1 (a) -/

theorem cast_law (n : ℕ) (hn : 0 < n) :
    ((3 * (n * n - 1) : ℕ) : ℤ) = 3 * ((n : ℤ) * n - 1) := by
  have h1 : 1 ≤ n * n := Nat.mul_pos hn hn
  push_cast [Nat.cast_sub h1]
  ring

/-- **Theorem 1 (a).**  If 4 divides `n` and an orthogonal Latin hypercube with `n`
runs and `n - 2` columns exists, then `3 (n² - 1)` is a sum of two squares. -/
theorem sq_add_sq_of_four_dvd (n : ℕ) (hn : 0 < n) (h4 : n % 4 = 0) (rows : List (List ℤ))
    (h : IsOLH n (n - 2) rows) : ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2 :=
  OLHForms.sq_add_sq_of_four_dvd_hasse (by omega) h4 rows h

/-- Theorem 1 (a), read the other way.  If 4 divides `n` and `3 (n² - 1)` is not a sum of two squares,
there is no design with `n - 2` columns. -/
theorem no_olh_of_not_sq_add_sq (n : ℕ) (hn : 0 < n) (h4 : n % 4 = 0)
    (hns : ¬ ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2) :
    ¬ ∃ D : List (List ℤ), IsOLH n (n - 2) D :=
  fun ⟨D, h⟩ => hns (sq_add_sq_of_four_dvd n hn h4 D h)

/-! ## Products of coprime numbers, and the factor 9 -/

theorem even_val_mul_coprime {A B q : ℕ} [hq : Fact q.Prime] (hA : A ≠ 0) (hB : B ≠ 0)
    (hc : Nat.Coprime A B) :
    Even (multiplicity q (A * B)) ↔ Even (multiplicity q A) ∧ Even (multiplicity q B) := by
  rw [Nat.multiplicity_mul hA hB]
  by_cases hqA : q ∣ A
  · have hqB : ¬ q ∣ B := fun hd =>
      hq.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hqA hd)
    rw [multiplicity_eq_zero_of_not_dvd hqB]
    simp
  · rw [multiplicity_eq_zero_of_not_dvd hqA]
    simp

/-- A product of two coprime positive numbers is a sum of two squares exactly when both are. -/
theorem sq_add_sq_mul_coprime {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hc : Nat.Coprime A B) :
    (∃ a b : ℕ, A * B = a ^ 2 + b ^ 2) ↔
      (∃ a b : ℕ, A = a ^ 2 + b ^ 2) ∧ (∃ c d : ℕ, B = c ^ 2 + d ^ 2) := by
  rw [sq_add_sq_iff_even, sq_add_sq_iff_even, sq_add_sq_iff_even]
  constructor
  · intro h
    refine ⟨fun q hq h3 => ?_, fun q hq h3 => ?_⟩
    · have : Fact q.Prime := ⟨hq⟩
      exact ((even_val_mul_coprime hA hB hc).mp (h q hq h3)).1
    · have : Fact q.Prime := ⟨hq⟩
      exact ((even_val_mul_coprime hA hB hc).mp (h q hq h3)).2
  · rintro ⟨h1, h2⟩ q hq h3
    have : Fact q.Prime := ⟨hq⟩
    exact (even_val_mul_coprime hA hB hc).mpr ⟨h1 q hq h3, h2 q hq h3⟩

/-- `9 W` is a sum of two squares exactly when `W` is. -/
theorem sq_add_sq_nine_mul (W : ℕ) :
    (∃ a b : ℕ, 9 * W = a ^ 2 + b ^ 2) ↔ ∃ a b : ℕ, W = a ^ 2 + b ^ 2 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos W with h0 | hpos
    · exact ⟨0, 0, by rw [h0]; rfl⟩
    · rw [sq_add_sq_iff_even] at h ⊢
      intro q hq h3
      have : Fact q.Prime := ⟨hq⟩
      have hev := h q hq h3
      rw [Nat.multiplicity_mul (by norm_num) (by omega), show (9 : ℕ) = 3 ^ 2 by norm_num,
        Nat.multiplicity_pow] at hev
      exact (Nat.even_add.mp hev).mp (even_two_mul _)
  · rintro ⟨a, b, hab⟩
    exact ⟨3 * a, 3 * b, by rw [hab]; ring⟩

/-! ## Run sizes `12m + 4` -/

/-- For `n = 12 m + 4` the equation of Theorem 1 (a) has a
solution exactly when `4 m + 1` and `12 m + 5` are both sums of two squares. -/
theorem law_iff_twelve (m : ℕ) :
    (∃ x y z : ℤ, z ≠ 0 ∧
        x * x + y * y = 3 * (((12 * m + 4 : ℕ) : ℤ) * ((12 * m + 4 : ℕ) : ℤ) - 1) * (z * z)) ↔
      (∃ a b : ℕ, 4 * m + 1 = a ^ 2 + b ^ 2) ∧ (∃ c d : ℕ, 12 * m + 5 = c ^ 2 + d ^ 2) := by
  have hN : 3 * ((12 * m + 4) * (12 * m + 4) - 1) = 9 * ((4 * m + 1) * (12 * m + 5)) := by
    have e : (12 * m + 4) * (12 * m + 4) = 3 * ((4 * m + 1) * (12 * m + 5)) + 1 := by ring
    omega
  have hcop : Nat.Coprime (4 * m + 1) (12 * m + 5) := by
    have e : 12 * m + 5 = 2 + 3 * (4 * m + 1) := by ring
    rw [e, Nat.coprime_add_mul_right_right, Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hpos : 0 < 3 * ((12 * m + 4) * (12 * m + 4) - 1) := by
    rw [hN]
    positivity
  rw [← cast_law (12 * m + 4) (by omega), law_iff_sq_add_sq _ hpos, hN, sq_add_sq_nine_mul,
    sq_add_sq_mul_coprime (by omega) (by omega) hcop]

end OLH
