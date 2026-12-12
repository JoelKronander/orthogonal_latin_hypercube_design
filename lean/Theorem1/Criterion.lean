import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Theorem1.MultiplesOfFour
import Theorem1.OddRunSizes

/-!
# Remarks on the condition of Theorem 1 for multiples of 4

* `sq_add_sq_mul_coprime`, `sq_add_sq_nine_mul`: sums of two squares and products;
* `law_iff_twelve`: for `n = 12m + 4` the condition holds exactly when `4m + 1` and `12m + 5` are both
  sums of two squares (remark in Section 3).

The condition itself is in `Theorem1/SumOfTwoSquares.lean`.  This file also brings the two parts of
Theorem 1 together for `Theorem1.lean`.
-/

namespace OLH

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

/-- For `n = 12 m + 4` the equation of Theorem 1 for multiples of 4 has a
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
