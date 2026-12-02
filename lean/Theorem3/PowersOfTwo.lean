import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Theorem1.Criterion
import Theorem3.Field

/-!
# Theorem 3 (b): the powers of two `n = 2^m`

* `pow_two_law`: for `m ≥ 1`, `3 (4^m - 1)` is a sum of two squares exactly when `m` is a power of 2.
* `olh_pow_two_iff`: for `m ≥ 2`, a design with `2^m` runs and `2^m - 2` columns exists exactly when
  `m` is a power of 2.
-/

namespace OLH

/-! ## Sums of two squares -/

theorem not_sq_add_sq_of_three_mod_four (A : ℕ) (h : A % 4 = 3) :
    ¬ ∃ a b : ℕ, A = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, e⟩
  have ha : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have e2 : A % 4 = ((a % 4) ^ 2 + (b % 4) ^ 2) % 4 := by
    rw [e, Nat.add_mod, Nat.pow_mod, Nat.pow_mod b]
    simp [Nat.add_mod]
  rw [h] at e2
  generalize a % 4 = x at ha e2
  generalize b % 4 = y at hb e2
  interval_cases x <;> interval_cases y <;> simp at e2

theorem four_pow_pos (r : ℕ) : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by norm_num)

theorem four_pow_mod_three (r : ℕ) : 4 ^ r % 3 = 1 := by
  rw [Nat.pow_mod]; simp

theorem four_pow_even (r : ℕ) (hr : 1 ≤ r) : 4 ^ r % 2 = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [pow_succ]; omega

theorem coprime_sub_add (X : ℕ) (hX : 1 ≤ X) (he : X % 2 = 0) : Nat.Coprime (X - 1) (X + 1) := by
  have e : X + 1 = 2 + (X - 1) := by omega
  rw [e, Nat.coprime_add_self_right]
  exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)))

/-- For even `m = 2r`: `3 (4^(2r) - 1)` is a sum of two squares exactly when `3 (4^r - 1)` is. -/
theorem law_double (r : ℕ) (hr : 1 ≤ r) :
    (∃ a b : ℕ, 3 * (4 ^ (2 * r) - 1) = a ^ 2 + b ^ 2) ↔ ∃ a b : ℕ, 3 * (4 ^ r - 1) = a ^ 2 + b ^ 2 := by
  have h1 := four_pow_pos r
  have h4 : 4 ≤ 4 ^ r := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have e : 3 * (4 ^ (2 * r) - 1) = (3 * (4 ^ r - 1)) * (4 ^ r + 1) := by
    obtain ⟨u, hu⟩ : ∃ u, 4 ^ r = u + 1 := ⟨4 ^ r - 1, by omega⟩
    rw [Nat.mul_comm 2 r, pow_mul, hu]
    have : (u + 1) ^ 2 - 1 = u * (u + 1 + 1) := by
      have : (u + 1) ^ 2 = u * (u + 1 + 1) + 1 := by ring
      omega
    rw [this]
    simp only [Nat.add_sub_cancel]
    ring
  have hc : Nat.Coprime (3 * (4 ^ r - 1)) (4 ^ r + 1) := by
    apply Nat.Coprime.mul_left
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by
        have := four_pow_mod_three r
        omega)
    · exact coprime_sub_add (4 ^ r) h1 (four_pow_even r hr)
  rw [e, sq_add_sq_mul_coprime (by omega) (by omega) hc]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, 2 ^ r, 1, ?_⟩
    have : (2 ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [this]; norm_num

/-- For odd `m ≥ 3`, `3 (4^m - 1)` is not a sum of two squares. -/
theorem law_odd (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    ¬ ∃ a b : ℕ, 3 * (4 ^ m - 1) = a ^ 2 + b ^ 2 := by
  have h8 : 8 ≤ 2 ^ m := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
  have hmod4 : 2 ^ (2 * s + 1) % 4 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    have : 2 ^ (2 * (u + 1) + 1) = 4 * 2 ^ (2 * u + 1) := by ring
    omega
  have hmod3 : 2 ^ (2 * s + 1) % 3 = 2 := by
    have : 2 ^ (2 * s + 1) = 2 * 4 ^ s := by rw [pow_succ, pow_mul]; norm_num; ring
    have h3 := four_pow_mod_three s
    omega
  have e : 3 * (4 ^ (2 * s + 1) - 1) = (2 ^ (2 * s + 1) - 1) * (3 * (2 ^ (2 * s + 1) + 1)) := by
    have h4 : 4 ^ (2 * s + 1) = (2 ^ (2 * s + 1)) ^ 2 := by
      have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [← pow_mul, Nat.mul_comm (2 * s + 1) 2, pow_mul, h22]
    obtain ⟨u, hu⟩ : ∃ u, 2 ^ (2 * s + 1) = u + 1 := ⟨2 ^ (2 * s + 1) - 1, by omega⟩
    rw [h4, hu]
    have : (u + 1) ^ 2 - 1 = u * (u + 1 + 1) := by
      have : (u + 1) ^ 2 = u * (u + 1 + 1) + 1 := by ring
      omega
    rw [this]
    simp only [Nat.add_sub_cancel]
    ring
  have hc : Nat.Coprime (2 ^ (2 * s + 1) - 1) (3 * (2 ^ (2 * s + 1) + 1)) := by
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
    · exact coprime_sub_add (2 ^ (2 * s + 1)) (by omega) (by omega)
  rw [e, sq_add_sq_mul_coprime (by omega) (by omega) hc]
  exact fun h => not_sq_add_sq_of_three_mod_four _ (by omega) h.1

/-- **`3 (4^m - 1)` is a sum of two squares exactly when `m` is a power of 2** (`m ≥ 1`). -/
theorem pow_two_law : ∀ (m : ℕ), 1 ≤ m →
    ((∃ a b : ℕ, 3 * (4 ^ m - 1) = a ^ 2 + b ^ 2) ↔ ∃ k : ℕ, m = 2 ^ k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
    · have hr1 : 1 ≤ r := by omega
      rw [hr, law_double r hr1, ih r (by omega) hr1]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + 1, by rw [pow_succ]; ring⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => rw [pow_zero] at hk; omega
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
    · rcases Nat.lt_or_ge m 3 with h3 | h3
      · have h1 : m = 1 := by omega
        subst h1
        exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, 3, by norm_num⟩⟩
      · constructor
        · intro h
          exact absurd h (law_odd m h3 (by omega))
        · rintro ⟨k, hk⟩
          cases k with
          | zero => rw [pow_zero] at hk; omega
          | succ k => rw [pow_succ] at hk; omega

/-! ## Designs -/

/-- If `m ≥ 2` is not a power of 2, no design with `2^m` runs has `2^m - 2` columns. -/
theorem no_olh_pow_two (m : ℕ) (hm : 2 ≤ m) (hnp : ¬ ∃ k : ℕ, m = 2 ^ k) :
    ¬ ∃ D : List (List ℤ), IsOLH (2 ^ m) (2 ^ m - 2) D := by
  have h4 : 2 ^ m % 4 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, m = u + 2 := ⟨m - 2, by omega⟩
    have : 2 ^ (u + 2) = 4 * 2 ^ u := by ring
    omega
  apply no_olh_of_not_sq_add_sq (2 ^ m) (by positivity) h4
  have e : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  rw [e, pow_two_law m (by omega)]
  exact hnp

theorem olh_4_2 : IsOLH 4 2 [[-3, -1], [-1, 3], [1, -3], [3, 1]] := by unfold IsOLH; decide +kernel

/-- **`2^m - 2` columns exactly for the powers of 2.**  For `m ≥ 2`, an orthogonal Latin hypercube
with `2^m` runs and `2^m - 2` columns exists if and only if `m` is a power of 2. -/
theorem olh_pow_two_iff (m : ℕ) (hm : 2 ≤ m) :
    (∃ D : List (List ℤ), IsOLH (2 ^ m) (2 ^ m - 2) D) ↔ ∃ k : ℕ, m = 2 ^ k := by
  constructor
  · intro h
    by_contra hnp
    exact no_olh_pow_two m hm hnp h
  · rintro ⟨k, rfl⟩
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hk1 : k = 1 := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp at hm
        · omega
      subst hk1
      exact ⟨_, olh_4_2⟩
    · exact rule_all k hk

end OLH
