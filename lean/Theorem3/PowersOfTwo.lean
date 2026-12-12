import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Theorem1.Criterion
import Theorem3.Field

/-!
# Theorem 3 (b): the powers of two `n = 2^m`

* `not_sq_add_sq_of_not_pow_two`: for `m ≥ 1` that is not a power of 2, `3 (4^m - 1)` is not a sum of
  two squares, by the divisor `2^t - 1` for the odd part `t` of `m`, as in the paper.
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

theorem four_pow_mod_three (r : ℕ) : 4 ^ r % 3 = 1 := by
  rw [Nat.pow_mod]; simp

/-- For every `J` there is a `Q` with `(D + 1)^J = D Q + 1` and `Q ≡ J (mod D)`: `Q` is the sum of the
powers `(D + 1)^i` for `i < J`, and each of them is 1 modulo `D`. -/
theorem geom_step (D : ℕ) : ∀ J : ℕ, ∃ Q : ℕ, (D + 1) ^ J = D * Q + 1 ∧ (D : ℤ) ∣ (Q : ℤ) - J := by
  intro J
  induction J with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ J ih =>
    obtain ⟨Q, hQ, c, hc⟩ := ih
    refine ⟨Q * (D + 1) + 1, by rw [pow_succ, hQ]; ring, Q + c, ?_⟩
    push_cast
    linear_combination hc

/-- If `D` is odd and `Q ≡ 2^k (mod D)`, then `Q` is prime to `D`. -/
theorem coprime_of_geom {D Q k : ℕ} (hD : D % 2 = 1) (hd : (D : ℤ) ∣ (Q : ℤ) - ((2 ^ k : ℕ) : ℤ)) :
    Nat.Coprime D Q := by
  apply Nat.coprime_of_dvd
  intro q hq hqD hqQ
  have h1 : (q : ℤ) ∣ (Q : ℤ) - ((2 ^ k : ℕ) : ℤ) := dvd_trans (Int.natCast_dvd_natCast.mpr hqD) hd
  have h2 : (q : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
    have h := dvd_sub (Int.natCast_dvd_natCast.mpr hqQ) h1
    have e : (Q : ℤ) - ((Q : ℤ) - ((2 ^ k : ℕ) : ℤ)) = ((2 ^ k : ℕ) : ℤ) := by ring
    rwa [e] at h
  have h3 : q ∣ 2 ^ k := Int.natCast_dvd_natCast.mp h2
  have h5 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h3)
  rw [h5] at hqD
  omega

/-- **`3 (4^m - 1)` is not a sum of two squares when `m` is not a power of 2**, as in Section 4.2 of the
paper.  Write `m = 2^s t` with `t ≥ 3` odd and `D = 2^t - 1`.  Then `D ≡ 3 (mod 4)`, `D` is prime to 3,
and `(4^m - 1)/D ≡ 2^(s+1) (mod D)` is prime to `D`.  So `3 (4^m - 1)` is the product of `D` and a number
prime to `D`, and `D` is not a sum of two squares. -/
theorem not_sq_add_sq_of_not_pow_two (m : ℕ) (hm : 1 ≤ m) (hnp : ¬ ∃ k : ℕ, m = 2 ^ k) :
    ¬ ∃ a b : ℕ, 3 * (4 ^ m - 1) = a ^ 2 + b ^ 2 := by
  obtain ⟨s, t, ⟨u, hu⟩, hmt⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by omega)
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · exfalso
      apply hnp
      exact ⟨s, by rw [hmt, hu, h0]; simp⟩
    · exact hpos
  obtain ⟨D, hD⟩ : ∃ D, 2 ^ t = D + 1 := ⟨2 ^ t - 1, by have := Nat.one_le_two_pow (n := t); omega⟩
  have hD4 : D % 4 = 3 := by
    obtain ⟨v, hv⟩ : ∃ v, t = v + 2 := ⟨t - 2, by omega⟩
    have h : 2 ^ t = 4 * 2 ^ v := by rw [hv]; ring
    omega
  have hD3 : D % 3 = 1 := by
    have h : 2 ^ t = 2 * 4 ^ u := by rw [hu, pow_succ, pow_mul]; norm_num; ring
    have h3 := four_pow_mod_three u
    omega
  have h4m : 4 ^ m = (D + 1) ^ (2 ^ (s + 1)) := by
    have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [← hD, ← pow_mul, hmt, h22, ← pow_mul]
    congr 1
    ring
  obtain ⟨Q, hQ, hd⟩ := geom_step D (2 ^ (s + 1))
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    have h1 : 1 < (D + 1) ^ (2 ^ (s + 1)) := Nat.one_lt_pow (by positivity) (by omega)
    omega
  have hc : Nat.Coprime D (3 * Q) := by
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
    · exact coprime_of_geom (by omega) hd
  have e : 3 * (4 ^ m - 1) = D * (3 * Q) := by
    rw [h4m, hQ]
    simp only [Nat.add_sub_cancel]
    ring
  rw [e, sq_add_sq_mul_coprime (by omega) (by omega) hc]
  exact fun h => not_sq_add_sq_of_three_mod_four _ hD4 h.1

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
  rw [e]
  exact not_sq_add_sq_of_not_pow_two m (by omega) hnp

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
