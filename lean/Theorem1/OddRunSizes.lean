import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Lemmas
import Theorem1.Proposition5
import Theorem1.Saturated

/-!
# Theorem 1 (b): the upper bounds from Proposition 5 for the other run sizes

With `S = OLHDist.colN n` (`3S = n(n² − 1)`) and Proposition 5 (`hasse_condition`):

* `saturated_only_odd_square`: an OLH(n, n − 1) with `n ≥ 3` exists only if `n` is an odd perfect
  square not divisible by 3.  It uses `saturated_square` (the discriminant), `le_one_of_two_mod_four`
  (no two orthogonal columns for `n ≡ 2 (mod 4)`), and `no_saturated_of_four_dvd`,
  `no_saturated_of_three_dvd` of `Theorem1/Saturated.lean`;
* `no_olh_five_mod_eight`: no OLH(n, n − 2) for `n ≡ 5 (mod 8)`;
* `no_olh_seven_mod_eight`: no OLH(n, n − 2) and no OLH(n, n − 3) for `n ≡ 7 (mod 8)`;
* `no_olh_plus`: no OLH(n, n − 2) and no OLH(n, n − 3) for `n ≡ 13, 17, 21 (mod 24)`;
* `no_olh_nineteen`: no OLH(n, n − 2) for `n ≡ 19 (mod 24)`;
* `odd_bound`: these statements as one bound `oddBound n` for an odd run size `n ≥ 3`;
* `no_olh_33_31`, `no_olh_35_33`, `no_olh_51_49`: the three run sizes of Appendix B at which
  Proposition 5 gives one less than Theorem 1 (b);
* `odd_bound_upto_61`: the upper bounds of Table 2 for the odd run sizes from 5 to 61;
* `kstar_5`, `kstar_7`: `k*(5) = 2` and `k*(7) = 3`.
-/

open OLHHasse

namespace OLHForms

variable {p : ℕ} [Fact p.Prime]

/-! ## The symbol of two integers -/

/-- The Hilbert symbol `(a, b)_p` of two integers. -/
noncomputable def hZ (p : ℕ) [Fact p.Prime] (a b : ℤ) : ℤ := hilb p (a : ℚ_[p]) (b : ℚ_[p])

theorem cast_ne {a : ℤ} (ha : a ≠ 0) : (a : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr ha

theorem hZ_sq {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : hZ p a b * hZ p a b = 1 :=
  (hilb_isSymbol p).sq_eq_one _ _ (cast_ne ha) (cast_ne hb)

theorem hZ_symm {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : hZ p a b = hZ p b a :=
  (hilb_isSymbol p).symm _ _ (cast_ne ha) (cast_ne hb)

theorem hZ_mul_left {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hZ p (a * b) c = hZ p a c * hZ p b c := by
  unfold hZ
  rw [Int.cast_mul]
  exact (hilb_isSymbol p).mul_left (cast_ne ha) (cast_ne hb) (cast_ne hc)

theorem hZ_mul_sq_left {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hZ p (a * (c * c)) b = hZ p a b := by
  unfold hZ
  rw [Int.cast_mul, Int.cast_mul]
  exact (hilb_isSymbol p).mul_sq_left (cast_ne ha) (cast_ne hb) (cast_ne hc)

theorem hZ_right_isSquare {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hsq : IsSquare (b : ℚ_[p])) :
    hZ p a b = 1 := by
  obtain ⟨m, hm⟩ := hsq
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply cast_ne (p := p) hb
    rw [hm, mul_zero]
  unfold hZ
  rw [hm]
  exact (hilb_isSymbol p).right_sq (cast_ne ha) hm0

theorem hZ_odd_units (hp2 : p ≠ 2) {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v) :
    hZ p u v = 1 :=
  hilb_odd_units hp2 hu hv

theorem hZ_neg_one_prime (hp4 : p % 4 = 3) {u : ℤ} (hu : (p : ℤ) ∣ u + 1) :
    hZ p u p = -1 := by
  unfold hZ
  rw [Int.cast_natCast]
  exact hilb_neg_one_prime hp4 hu

theorem hZ_two_units {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    hZ 2 u v = if u % 4 = 3 ∧ v % 4 = 3 then -1 else 1 :=
  hilb_two_units hu hv

theorem hZ_two_unit_two {u : ℤ} (hu : u % 2 = 1) :
    hZ 2 u 2 = if u % 8 = 3 ∨ u % 8 = 5 then -1 else 1 := by
  unfold hZ
  rw [Int.cast_ofNat]
  exact hilb_two_unit_two hu

/-! ## `R_p` through symbols of integers -/

theorem pow_of_sq_one {x : ℤ} (hx : x * x = 1) (k : ℕ) :
    x ^ k = if k % 2 = 0 then 1 else x := by
  obtain ⟨j, hj | hj⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  · subst hj
    rw [pow_mul, pow_two, hx, one_pow, ite_eq_left (by omega)]
  · subst hj
    rw [pow_succ, pow_mul, pow_two, hx, one_pow, one_mul, ite_eq_right (by omega)]

theorem triangle_parity : ∀ k : ℕ, (k * (k - 1) / 2) % 2 = if k % 4 < 2 then 0 else 1
  | 0 => by simp
  | k + 1 => by
      have ih := triangle_parity k
      have e := triangle_succ k
      split_ifs at ih ⊢ <;> omega

/-- `R_p` as a product of at most three symbols of integers. -/
theorem Rp_eq (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 2 ≤ n) :
    Rp p n k = (if k % 4 < 2 then 1 else hZ p (OLHDist.colN n) (-1)) *
      (if k % 2 = 0 then 1 else hZ p (OLHDist.colN n) (-(n : ℤ))) * hZ p n (-1) := by
  have hS0 : OLHDist.colN n ≠ 0 := ne_of_gt (OLHDist.colN_pos n hn)
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hnn0 : (-(n : ℤ)) ≠ 0 := by omega
  have hs := hilb_isSymbol p
  unfold Rp RR
  have e1 : hilb p ((OLHDist.colN n : ℤ) : ℚ_[p]) (-1) = hZ p (OLHDist.colN n) (-1) := by
    unfold hZ
    rw [Int.cast_neg, Int.cast_one]
  have e2 : hilb p (((OLHDist.colN n : ℤ) : ℚ_[p]) ^ k) (-(n : ℚ_[p])) =
      hZ p (OLHDist.colN n) (-(n : ℤ)) ^ k := by
    have e : (-(n : ℚ_[p])) = ((-(n : ℤ) : ℤ) : ℚ_[p]) := by
      rw [Int.cast_neg, Int.cast_natCast]
    unfold hZ
    rw [e, hs.symm _ _ (pow_ne_zero k (cast_ne hS0)) (cast_ne hnn0),
      hs.pow_right (cast_ne hnn0) (cast_ne hS0) k, hs.symm _ _ (cast_ne hnn0) (cast_ne hS0)]
  have e3 : hilb p (n : ℚ_[p]) (-1) = hZ p n (-1) := by
    unfold hZ
    rw [Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [e1, e2, e3, pow_of_sq_one (hZ_sq hS0 (by norm_num)), pow_of_sq_one (hZ_sq hS0 hnn0),
    triangle_parity]
  by_cases hk : k % 4 < 2 <;> simp [hk]

/-! ## The prime 2 -/

theorem Rp_two_five {n : ℕ} (h8 : n % 8 = 5) : Rp 2 n (n - 2) = -1 := by
  have hn : 2 ≤ n := by omega
  rw [Rp_eq 2 n (n - 2) hn, ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, n = 8 * j + 5 := ⟨n / 8, by omega⟩
  have h3 := OLHDist.three_colN (8 * j + 5)
  obtain ⟨W, hW⟩ : ∃ W : ℤ, ((8 * j + 5 : ℕ) : ℤ) * (((8 * j + 5 : ℕ) : ℤ) ^ 2 - 1)
      = 8 * (2 * W + 1) := ⟨32 * (j : ℤ) ^ 3 + 60 * (j : ℤ) ^ 2 + 37 * j + 7, by push_cast; ring⟩
  rw [hW] at h3
  obtain ⟨u, hu⟩ : ∃ u : ℤ, OLHDist.colN (8 * j + 5) = 8 * u :=
    ⟨OLHDist.colN (8 * j + 5) / 8, by omega⟩
  have hu2 : u % 2 = 1 := by omega
  have hu0 : u ≠ 0 := by omega
  have hSu : OLHDist.colN (8 * j + 5) = 2 * u * (2 * 2) := by rw [hu]; ring
  have h20 : (2 : ℤ) ≠ 0 := by norm_num
  have hm0 : (-1 : ℤ) ≠ 0 := by norm_num
  have hnn0 : (-((8 * j + 5 : ℕ) : ℤ)) ≠ 0 := by omega
  rw [hSu, hZ_mul_sq_left (mul_ne_zero h20 hu0) hm0 h20,
    hZ_mul_sq_left (mul_ne_zero h20 hu0) hnn0 h20, hZ_mul_left h20 hu0 hm0,
    hZ_mul_left h20 hu0 hnn0]
  have v1 : hZ 2 2 (-1) = 1 := by
    rw [hZ_symm h20 hm0, hZ_two_unit_two (by norm_num), ite_eq_right (by norm_num)]
  have v2 : hZ 2 2 (-((8 * j + 5 : ℕ) : ℤ)) = -1 := by
    rw [hZ_symm h20 hnn0, hZ_two_unit_two (by omega), ite_eq_left (by omega)]
  have v3 : hZ 2 u (-1) * hZ 2 u (-((8 * j + 5 : ℕ) : ℤ)) = 1 := by
    rw [hZ_two_units hu2 (by norm_num), hZ_two_units hu2 (by omega)]
    by_cases h4 : u % 4 = 3
    · rw [ite_eq_left ⟨h4, by norm_num⟩, ite_eq_left ⟨h4, by omega⟩]
      norm_num
    · rw [ite_eq_right (fun h => h4 h.1), ite_eq_right (fun h => h4 h.1)]
      norm_num
  have v4 : hZ 2 ((8 * j + 5 : ℕ) : ℤ) (-1) = 1 := by
    rw [hZ_two_units (by omega) (by norm_num), ite_eq_right (by omega)]
  rw [v1, v2, v4]
  linear_combination (-1 : ℤ) * v3

theorem Rp_two_seven_a {n : ℕ} (h8 : n % 8 = 7) : Rp 2 n (n - 2) = -1 := by
  have hn : 2 ≤ n := by omega
  have hS0 : OLHDist.colN n ≠ 0 := ne_of_gt (OLHDist.colN_pos n hn)
  rw [Rp_eq 2 n (n - 2) hn, ite_eq_left (by omega), ite_eq_right (by omega),
    hZ_right_isSquare hS0 (by omega) (isSquare_two_of_mod_eight (by omega)),
    hZ_two_units (by omega) (by norm_num), ite_eq_left ⟨by omega, by norm_num⟩]
  norm_num

theorem Rp_two_seven_b {n : ℕ} (h8 : n % 8 = 7) : Rp 2 n (n - 3) = -1 := by
  have hn : 2 ≤ n := by omega
  rw [Rp_eq 2 n (n - 3) hn, ite_eq_left (by omega), ite_eq_left (by omega),
    hZ_two_units (by omega) (by norm_num), ite_eq_left ⟨by omega, by norm_num⟩]
  norm_num

/-- If `-n` is a square in `ℚ_p` and `k` is even, then `-(n S^k)` is a square in `ℚ_p`. -/
theorem isSquare_neg_delta {n k : ℕ} (hk : k % 2 = 0)
    (hsq : IsSquare ((-(n : ℤ) : ℤ) : ℚ_[p])) :
    IsSquare (-((n : ℚ_[p]) * ((OLHDist.colN n : ℤ) : ℚ_[p]) ^ k)) := by
  obtain ⟨m, hm⟩ := hsq
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  refine ⟨m * ((OLHDist.colN n : ℤ) : ℚ_[p]) ^ t, ?_⟩
  rw [Int.cast_neg, Int.cast_natCast] at hm
  linear_combination (((OLHDist.colN n : ℤ) : ℚ_[p]) ^ t * ((OLHDist.colN n : ℤ) : ℚ_[p]) ^ t) * hm

/-! ## Odd primes -/

theorem not_dvd_one : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have h2 := Int.natAbs_dvd_natAbs.mpr h
  simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] at h2
  exact (Fact.out : p.Prime).one_lt.ne' h2

theorem not_dvd_neg_one : ¬ (p : ℤ) ∣ -1 := fun h => not_dvd_one ((dvd_neg).mp h)

/-- If `9 S = p^(2e+1) W` with `p ∤ W`, then `(S, x)_p = (p, x)_p` for `x` prime to `p`. -/
theorem hZ_colN_eq (hp2 : p ≠ 2) {n : ℕ} (hn : 2 ≤ n) {e : ℕ} {W x : ℤ}
    (h9 : 9 * OLHDist.colN n = (p : ℤ) ^ (2 * e + 1) * W) (hW : ¬ (p : ℤ) ∣ W)
    (hx : ¬ (p : ℤ) ∣ x) : hZ p (OLHDist.colN n) x = hZ p p x := by
  have hp := (Fact.out : p.Prime)
  have hS0 : OLHDist.colN n ≠ 0 := ne_of_gt (OLHDist.colN_pos n hn)
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hW0 : W ≠ 0 := by rintro rfl; exact hW (dvd_zero _)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  have e1 : OLHDist.colN n * (3 * 3) = (p : ℤ) * W * ((p : ℤ) ^ e * (p : ℤ) ^ e) := by
    have e2 : (p : ℤ) ^ (2 * e + 1) = (p : ℤ) * ((p : ℤ) ^ e * (p : ℤ) ^ e) := by ring
    rw [e2] at h9
    linear_combination h9
  rw [← hZ_mul_sq_left hS0 hx0 (by norm_num : (3 : ℤ) ≠ 0), e1,
    hZ_mul_sq_left (mul_ne_zero hp0 hW0) hx0 (pow_ne_zero e hp0), hZ_mul_left hp0 hW0 hx0,
    hZ_odd_units hp2 hW hx, mul_one]

/-- The symbols at a prime `p ≡ 3 (mod 4)` that divides `n + 1` and divides `S` to an odd
power, for `n ≡ 1 (mod 4)`. -/
theorem Rp_odd_plus {n : ℕ} (hn : 5 ≤ n) (hn4 : n % 4 = 1) (hp4 : p % 4 = 3)
    (hpn : (p : ℤ) ∣ (n : ℤ) + 1) {e : ℕ} {W : ℤ}
    (h9 : 9 * OLHDist.colN n = (p : ℤ) ^ (2 * e + 1) * W) (hW : ¬ (p : ℤ) ∣ W) :
    Rp p n (n - 2) = -1 ∧ Rp p n (n - 3) = -1 ∧
      IsSquare (-((n : ℚ_[p]) * ((OLHDist.colN n : ℤ) : ℚ_[p]) ^ (n - 3))) := by
  have hp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn2 : 2 ≤ n := by omega
  have hpn' : ¬ (p : ℤ) ∣ (n : ℤ) := by
    intro h
    apply not_dvd_one (p := p)
    have := dvd_sub hpn h
    simpa using this
  have hpnn : ¬ (p : ℤ) ∣ -(n : ℤ) := fun h => hpn' ((dvd_neg).mp h)
  have hsq : IsSquare ((-(n : ℤ) : ℤ) : ℚ_[p]) := by
    apply isSquare_odd_of_mod hp2
    have : -(n : ℤ) - 1 = -((n : ℤ) + 1) := by ring
    rw [this]
    exact (dvd_neg).mpr hpn
  have v1 : hZ p p (-1) = -1 := by
    rw [hZ_symm hp0 (by norm_num)]
    exact hZ_neg_one_prime hp4 (by norm_num)
  have v2 : hZ p p (-(n : ℤ)) = 1 := hZ_right_isSquare hp0 (by omega) hsq
  have v3 : hZ p n (-1) = 1 := hZ_odd_units hp2 hpn' not_dvd_neg_one
  refine ⟨?_, ?_, isSquare_neg_delta (by omega) hsq⟩
  · rw [Rp_eq p n (n - 2) hn2, ite_eq_right (by omega), ite_eq_right (by omega),
      hZ_colN_eq hp2 hn2 h9 hW not_dvd_neg_one, hZ_colN_eq hp2 hn2 h9 hW hpnn, v1, v2, v3]
    norm_num
  · rw [Rp_eq p n (n - 3) hn2, ite_eq_right (by omega), ite_eq_left (by omega),
      hZ_colN_eq hp2 hn2 h9 hW not_dvd_neg_one, v1, v3]
    norm_num

/-- The symbols at a prime `p ≡ 3 (mod 4)` that divides `n - 1` and divides `S` to an odd
power, for `n ≡ 3 (mod 4)`. -/
theorem Rp_odd_minus {n : ℕ} (hn : 3 ≤ n) (hn4 : n % 4 = 3) (hp4 : p % 4 = 3)
    (hpn : (p : ℤ) ∣ (n : ℤ) - 1) {e : ℕ} {W : ℤ}
    (h9 : 9 * OLHDist.colN n = (p : ℤ) ^ (2 * e + 1) * W) (hW : ¬ (p : ℤ) ∣ W) :
    Rp p n (n - 2) = -1 := by
  have hp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn2 : 2 ≤ n := by omega
  have hpn' : ¬ (p : ℤ) ∣ (n : ℤ) := by
    intro h
    apply not_dvd_one (p := p)
    have := dvd_sub h hpn
    simpa using this
  have hpnn : ¬ (p : ℤ) ∣ -(n : ℤ) := fun h => hpn' ((dvd_neg).mp h)
  have v2 : hZ p p (-(n : ℤ)) = -1 := by
    rw [hZ_symm hp0 (by omega)]
    apply hZ_neg_one_prime hp4
    have : -(n : ℤ) + 1 = -((n : ℤ) - 1) := by ring
    rw [this]
    exact (dvd_neg).mpr hpn
  have v3 : hZ p n (-1) = 1 := hZ_odd_units hp2 hpn' not_dvd_neg_one
  rw [Rp_eq p n (n - 2) hn2, ite_eq_left (by omega), ite_eq_right (by omega),
    hZ_colN_eq hp2 hn2 h9 hW hpnn, v2, v3]
  norm_num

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

/-! ## The factorisation of `9 S` for `n ≡ 13, 17, 21` and `19 (mod 24)` -/

theorem nine_colN (n : ℕ) :
    9 * OLHDist.colN n = 3 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) + 1) := by
  have h3 := OLHDist.three_colN n
  linear_combination 3 * h3

theorem not_dvd_cast {q : ℕ} {a : ℕ} (h : ¬ q ∣ a) : ¬ (q : ℤ) ∣ (a : ℤ) :=
  fun h' => h (Int.natCast_dvd_natCast.mp h')

/-- `n ≡ 13, 17, 21 (mod 24)`: the prime and the factorisation of `9 S`. -/
theorem factor_plus {n : ℕ} (h24 : n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 21) :
    ∃ (q e : ℕ) (W : ℤ), q.Prime ∧ q % 4 = 3 ∧ (q : ℤ) ∣ (n : ℤ) + 1 ∧
      9 * OLHDist.colN n = (q : ℤ) ^ (2 * e + 1) * W ∧ ¬ (q : ℤ) ∣ W := by
  obtain ⟨m, hm⟩ : ∃ m, n + 1 = 2 * m := ⟨(n + 1) / 2, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- a prime `q ≡ 3 (mod 4)` with `q ∣ m`, and `3 m = q^(2e+1) w'` up to the factor 3
  have key : ∃ q e w c : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ m ∧ ¬ q ∣ w ∧ ¬ q ∣ c ∧
      3 * m = q ^ (2 * e + 1) * w * c := by
    by_cases h17 : n % 24 = 17
    · obtain ⟨q, e, w, hq, hq4, hQ, hw⟩ := exists_prime_three_mod_four (3 * m) (by omega)
      refine ⟨q, e, w, 1, hq, hq4, ?_, hw, ?_, by rw [hQ, mul_one]⟩
      · have h3m : q ∣ 3 * m := by rw [hQ]; exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) w
        rcases (Nat.Prime.dvd_mul hq).mp h3m with h1 | h1
        · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h1
          rw [this]
          omega
        · exact h1
      · intro h1
        exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
    · obtain ⟨q, e, w, hq, hq4, hQ, hw⟩ := exists_prime_three_mod_four m (by omega)
      have hqm : q ∣ m := by rw [hQ]; exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) w
      refine ⟨q, e, w, 3, hq, hq4, hqm, hw, ?_, by rw [hQ]; ring⟩
      intro h1
      have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h1
      rw [this] at hqm
      omega
  obtain ⟨q, e, w, c, hq, hq4, hqm, hw, hc, h3m⟩ := key
  have hq1 : q ∣ n + 1 := by rw [hm]; exact dvd_mul_of_dvd_right hqm 2
  have hq2 : ¬ q ∣ 2 := by
    intro h1
    have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1
    omega
  have hqn : ¬ q ∣ n := by
    intro h1
    have h2 : q ∣ 1 := (Nat.dvd_add_right h1).mp hq1
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have hqn' : ¬ q ∣ n' := by
    intro h1
    have h3 : n + 1 = n' + 2 := by omega
    rw [h3] at hq1
    exact hq2 ((Nat.dvd_add_right h1).mp hq1)
  have hq1' : (q : ℤ) ∣ (n : ℤ) + 1 := by
    have h1 := Int.natCast_dvd_natCast.mpr hq1
    push_cast at h1
    exact h1
  refine ⟨q, e, ((2 * n * n' * w * c : ℕ) : ℤ), hq, hq4, hq1', ?_, ?_⟩
  · rw [nine_colN]
    have e1 : ((n : ℤ) + 1) = 2 * (m : ℤ) := by exact_mod_cast hm
    have e2 : (n : ℤ) - 1 = (n' : ℤ) := by rw [hn']; push_cast; ring
    have e3 : (3 : ℤ) * (m : ℤ) = (q : ℤ) ^ (2 * e + 1) * (w : ℤ) * (c : ℤ) := by
      exact_mod_cast h3m
    rw [e1, e2]
    push_cast
    linear_combination (2 * (n : ℤ) * (n' : ℤ)) * e3
  · apply not_dvd_cast
    intro h1
    rcases (Nat.Prime.dvd_mul hq).mp h1 with h1 | h1
    · rcases (Nat.Prime.dvd_mul hq).mp h1 with h1 | h1
      · rcases (Nat.Prime.dvd_mul hq).mp h1 with h1 | h1
        · rcases (Nat.Prime.dvd_mul hq).mp h1 with h1 | h1
          · exact hq2 h1
          · exact hqn h1
        · exact hqn' h1
      · exact hw h1
    · exact hc h1

/-- `n ≡ 19 (mod 24)`: the prime and the factorisation of `9 S`. -/
theorem factor_minus {n : ℕ} (h24 : n % 24 = 19) :
    ∃ (q e : ℕ) (W : ℤ), q.Prime ∧ q % 4 = 3 ∧ (q : ℤ) ∣ (n : ℤ) - 1 ∧
      9 * OLHDist.colN n = (q : ℤ) ^ (2 * e + 1) * W ∧ ¬ (q : ℤ) ∣ W := by
  obtain ⟨a, ha⟩ : ∃ a, n = 2 * a + 1 := ⟨(n - 1) / 2, by omega⟩
  obtain ⟨q, e, w, hq, hq4, hQ, hw⟩ := exists_prime_three_mod_four (3 * a) (by omega)
  have hqa : q ∣ a := by
    have h3a : q ∣ 3 * a := by rw [hQ]; exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) w
    rcases (Nat.Prime.dvd_mul hq).mp h3a with h1 | h1
    · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h1
      rw [this]
      omega
    · exact h1
  have hq2 : ¬ q ∣ 2 := by
    intro h1
    have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1
    omega
  have hq1 : q ∣ 2 * a := dvd_mul_of_dvd_right hqa 2
  have hqn : ¬ q ∣ n := by
    intro h1
    rw [ha] at h1
    have h2 : q ∣ 1 := (Nat.dvd_add_right hq1).mp h1
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have hqn1 : ¬ q ∣ n + 1 := by
    intro h1
    have h3 : n + 1 = 2 * a + 2 := by omega
    rw [h3] at h1
    exact hq2 ((Nat.dvd_add_right hq1).mp h1)
  refine ⟨q, e, ((2 * n * (n + 1) * w : ℕ) : ℤ), hq, hq4, ?_, ?_, ?_⟩
  · have e2 : (n : ℤ) - 1 = ((2 * a : ℕ) : ℤ) := by rw [ha]; push_cast; ring
    rw [e2]
    exact Int.natCast_dvd_natCast.mpr hq1
  · rw [nine_colN]
    have e2 : (n : ℤ) - 1 = 2 * (a : ℤ) := by rw [ha]; push_cast; ring
    have e3 : (3 : ℤ) * (a : ℤ) = (q : ℤ) ^ (2 * e + 1) * (w : ℤ) := by exact_mod_cast hQ
    rw [e2]
    push_cast
    linear_combination (2 * (n : ℤ) * ((n : ℤ) + 1)) * e3
  · apply not_dvd_cast
    intro h1
    rcases (Nat.Prime.dvd_mul hq).mp h1 with h1 | h1
    · rcases (Nat.Prime.dvd_mul hq).mp h1 with h1 | h1
      · rcases (Nat.Prime.dvd_mul hq).mp h1 with h1 | h1
        · exact hq2 h1
        · exact hqn h1
      · exact hqn1 h1
    · exact hw h1

/-! ## Theorem 1 (b) -/

/-- **Theorem 1 (b), `n − 1` columns, odd run sizes.** An OLH(n, n - 1) with `n` odd exists only if
`n` is a perfect square. -/
theorem saturated_square {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) (rows : List (List Int))
    (h : OLH.IsOLH n (n - 1) rows) : ∃ m : ℕ, n = m * m := by
  have hsq := (hasse_condition h (by omega)).1 (by omega)
  obtain ⟨t, ht⟩ : ∃ t, n - 1 = 2 * t := ⟨(n - 1) / 2, by omega⟩
  have hS0 : ((OLHDist.colN n : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (ne_of_gt (OLHDist.colN_pos n (by omega)))
  have h2 : IsSquare (((OLHDist.colN n : ℤ) : ℚ) ^ (n - 1)) := by
    rw [ht, pow_mul']
    exact ⟨((OLHDist.colN n : ℤ) : ℚ) ^ t, pow_two _⟩
  have h3 : IsSquare ((n : ℚ)) := by
    have h4 := hsq.div h2
    rwa [mul_div_assoc, div_self (pow_ne_zero _ hS0), mul_one] at h4
  obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp h3
  exact ⟨m, hm⟩

/-- For `n ≡ 2 (mod 4)` no two columns are orthogonal: a design has at most one column. -/
theorem le_one_of_two_mod_four {n k : ℕ} {rows : List (List Int)} (h : OLH.IsOLH n k rows)
    (h4 : n % 4 = 2) : k ≤ 1 := by
  by_contra hk
  have h0k : 0 < k := by omega
  have h1k : 1 < k := by omega
  have horth := OLHDist.olh_orth h 0 (Finset.mem_range.mpr h0k) 1 (Finset.mem_range.mpr h1k)
  rw [ite_eq_right (by norm_num)] at horth
  have hs0 := OLHDist.olh_sum h 0 (Finset.mem_range.mpr h0k)
  have hs1 := OLHDist.olh_sum h 1 (Finset.mem_range.mpr h1k)
  -- every entry is odd
  have hodd : ∀ l, l < k → ∀ i ∈ Finset.range n, ∃ c : ℤ, OLHDist.ent rows i l = 2 * c + 1 := by
    intro l hl i hi
    obtain ⟨hlen, _, hperm, _⟩ := h
    have hmem : OLHDist.ent rows i l ∈ OLH.col rows l := by
      rw [OLHDist.col_eq rows n hlen l]
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩
    have hmem2 := (hperm l hl).mem_iff.mp hmem
    rw [OLHDist.levels_eq] at hmem2
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem2
    exact ⟨(j : ℤ) - (n : ℤ) / 2, by rw [← hj]; omega⟩
  -- `x y = (x - 1)(y - 1) + x + y - 1`, summed over the runs
  have key : ∑ i ∈ Finset.range n, OLHDist.ent rows i 0 * OLHDist.ent rows i 1
      = ∑ i ∈ Finset.range n, (OLHDist.ent rows i 0 - 1) * (OLHDist.ent rows i 1 - 1)
        + ∑ i ∈ Finset.range n, OLHDist.ent rows i 0
        + ∑ i ∈ Finset.range n, OLHDist.ent rows i 1 - ∑ _i ∈ Finset.range n, (1 : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hdvd : (4 : ℤ) ∣
      ∑ i ∈ Finset.range n, (OLHDist.ent rows i 0 - 1) * (OLHDist.ent rows i 1 - 1) := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨c, hc⟩ := hodd 0 h0k i hi
    obtain ⟨d, hd⟩ := hodd 1 h1k i hi
    exact ⟨c * d, by rw [hc, hd]; ring⟩
  obtain ⟨A, hA⟩ := hdvd
  rw [horth, hA, hs0, hs1, Finset.sum_const, Finset.card_range] at key
  simp only [nsmul_eq_mul, mul_one] at key
  omega

/-- **Theorem 1 (b), `n − 1` columns.** An OLH(n, n - 1) with `n ≥ 3` exists only if `n` is an odd
perfect square that is not divisible by 3. -/
theorem saturated_only_odd_square {n : ℕ} (hn : 3 ≤ n) (rows : List (List Int))
    (h : OLH.IsOLH n (n - 1) rows) : n % 2 = 1 ∧ n % 3 ≠ 0 ∧ ∃ m : ℕ, n = m * m := by
  have h3 : n % 3 ≠ 0 := fun h3 => OLH.no_saturated_of_three_dvd n (by omega) h3 rows h
  have h2 : n % 2 = 1 := by
    by_contra hcon
    have h4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
    rcases h4 with h4 | h4
    · exact OLH.no_saturated_of_four_dvd n (by omega) h4 rows h
    · have := le_one_of_two_mod_four h h4
      omega
  exact ⟨h2, h3, saturated_square hn h2 rows h⟩

/-- **Theorem 1 (b), `n ≡ 5 (mod 8)`.** No OLH(n, n - 2) for `n ≡ 5 (mod 8)`. -/
theorem no_olh_five_mod_eight {n : ℕ} (h8 : n % 8 = 5) (rows : List (List Int)) :
    ¬ OLH.IsOLH n (n - 2) rows := by
  intro h
  have h1 := ((hasse_condition h (by omega)).2 2).2.1 (by omega)
  rw [Rp_two_five h8] at h1
  exact absurd h1 (by norm_num)

/-- **Theorem 1 (b), `n ≡ 7 (mod 8)`.** No OLH(n, n - 2) and no OLH(n, n - 3) for `n ≡ 7 (mod 8)`. -/
theorem no_olh_seven_mod_eight {n : ℕ} (h8 : n % 8 = 7) (rows : List (List Int)) :
    ¬ OLH.IsOLH n (n - 2) rows ∧ ¬ OLH.IsOLH n (n - 3) rows := by
  constructor
  · intro h
    have h1 := ((hasse_condition h (by omega)).2 2).2.1 (by omega)
    rw [Rp_two_seven_a h8] at h1
    exact absurd h1 (by norm_num)
  · intro h
    have h1 := ((hasse_condition h (by omega)).2 2).2.2 (by omega)
      (isSquare_neg_delta (by omega) (isSquare_two_of_mod_eight (by omega)))
    rw [Rp_two_seven_b h8] at h1
    exact absurd h1 (by norm_num)

/-- **Theorem 1 (b), `n ≡ 13, 17, 21 (mod 24)`.** No OLH(n, n - 2) and no OLH(n, n - 3) for
`n ≡ 13, 17, 21 (mod 24)`. -/
theorem no_olh_plus {n : ℕ} (h24 : n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 21)
    (rows : List (List Int)) : ¬ OLH.IsOLH n (n - 2) rows ∧ ¬ OLH.IsOLH n (n - 3) rows := by
  obtain ⟨q, e, W, hq, hq4, hqn, h9, hW⟩ := factor_plus h24
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r1, r2, hsq⟩ := Rp_odd_plus (p := q) (by omega) (by omega) hq4 hqn h9 hW
  constructor
  · intro h
    have h1 := ((hasse_condition h (by omega)).2 q).2.1 (by omega)
    rw [r1] at h1
    exact absurd h1 (by norm_num)
  · intro h
    have h1 := ((hasse_condition h (by omega)).2 q).2.2 (by omega) hsq
    rw [r2] at h1
    exact absurd h1 (by norm_num)

/-- **Theorem 1 (b), `n ≡ 19 (mod 24)`.** No OLH(n, n - 2) for `n ≡ 19 (mod 24)`. -/
theorem no_olh_nineteen {n : ℕ} (h24 : n % 24 = 19) (rows : List (List Int)) :
    ¬ OLH.IsOLH n (n - 2) rows := by
  obtain ⟨q, e, W, hq, hq4, hqn, h9, hW⟩ := factor_minus h24
  have : Fact q.Prime := ⟨hq⟩
  have r1 := Rp_odd_minus (p := q) (by omega) (by omega) hq4 hqn h9 hW
  intro h
  have h1 := ((hasse_condition h (by omega)).2 q).2.1 (by omega)
  rw [r1] at h1
  exact absurd h1 (by norm_num)

/-! ## Bounds on the number of columns -/

/-- If no design with `n` runs has `t` columns, every design with `n` runs has fewer. -/
theorem lt_of_no_olh {n t k : ℕ} (hno : ¬ ∃ D : List (List Int), OLH.IsOLH n t D)
    {D : List (List Int)} (h : OLH.IsOLH n k D) : k < t := by
  by_contra hk
  exact hno (OLH.exists_fewer (by omega) ⟨D, h⟩)

/-- The bound of Theorem 1 (b) for an odd run size `n ≥ 3`. -/
def oddBound (n : ℕ) : ℕ :=
  if n % 8 = 7 ∨ n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 21 then n - 4
  else if n % 8 = 5 ∨ n % 24 = 19 then n - 3
  else if n % 3 ≠ 0 ∧ (List.range (n + 1)).any (fun m => m * m == n) = true then n - 1
  else n - 2

/-- **Theorem 1 (b) as one bound**: a design with an odd number `n ≥ 3` of runs has at most
`oddBound n` columns. -/
theorem odd_bound {n k : ℕ} {D : List (List Int)} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (h : OLH.IsOLH n k D) : k ≤ oddBound n := by
  unfold oddBound
  split_ifs with h1 h2 h3
  · have hno : ¬ ∃ D : List (List Int), OLH.IsOLH n (n - 3) D := by
      rintro ⟨D', h'⟩
      rcases h1 with h1 | h1
      · exact (no_olh_seven_mod_eight h1 D').2 h'
      · exact (no_olh_plus h1 D').2 h'
    have := lt_of_no_olh hno h
    omega
  · have hno : ¬ ∃ D : List (List Int), OLH.IsOLH n (n - 2) D := by
      rintro ⟨D', h'⟩
      rcases h2 with h2 | h2
      · exact no_olh_five_mod_eight h2 D' h'
      · exact no_olh_nineteen h2 D' h'
    have := lt_of_no_olh hno h
    omega
  · have := cols_lt_runs h (by omega)
    omega
  · have hno : ¬ ∃ D : List (List Int), OLH.IsOLH n (n - 1) D := by
      rintro ⟨D', h'⟩
      obtain ⟨_, h3', m, hm⟩ := saturated_only_odd_square hn D' h'
      apply h3
      refine ⟨h3', ?_⟩
      rw [List.any_eq_true]
      refine ⟨m, List.mem_range.mpr ?_, by simp [hm]⟩
      have : m ≤ m * m := Nat.le_mul_self m
      omega
    have := lt_of_no_olh hno h
    omega

/-! ## Three run sizes at which Proposition 5 gives one less than Theorem 1 (b) -/

theorem hZ_left_isSquare {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hsq : IsSquare (a : ℚ_[p])) :
    hZ p a b = 1 := by
  rw [hZ_symm ha hb]
  exact hZ_right_isSquare hb ha hsq

theorem hZ_mul_right {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hZ p a (b * c) = hZ p a b * hZ p a c := by
  unfold hZ
  rw [Int.cast_mul]
  exact (hilb_isSymbol p).mul_right _ _ _ (cast_ne ha) (cast_ne hb) (cast_ne hc)

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem colN_33 : OLHDist.colN 33 = 11968 := by
  have h := OLHDist.three_colN 33
  norm_num at h
  omega

theorem colN_35 : OLHDist.colN 35 = 14280 := by
  have h := OLHDist.three_colN 35
  norm_num at h
  omega

theorem colN_51 : OLHDist.colN 51 = 44200 := by
  have h := OLHDist.three_colN 51
  norm_num at h
  omega

/-- 33 runs, 31 columns: `R_3 = -1`. -/
theorem Rp_33 : Rp 3 33 31 = -1 := by
  have hsq : IsSquare ((11968 : ℤ) : ℚ_[3]) :=
    isSquare_odd_of_mod (by norm_num) (by norm_num)
  rw [Rp_eq 3 33 31 (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), colN_33,
    hZ_left_isSquare (by norm_num) (by norm_num) hsq,
    hZ_left_isSquare (by norm_num) (by norm_num) hsq]
  have e : ((33 : ℕ) : ℤ) = 3 * 11 := by norm_num
  rw [e, hZ_mul_left (by norm_num) (by norm_num) (by norm_num),
    hZ_symm (a := 3) (b := -1) (by norm_num) (by norm_num),
    hZ_odd_units (u := 11) (v := -1) (by norm_num) (by norm_num) (by norm_num)]
  have v : hZ 3 (-1) 3 = -1 := hZ_neg_one_prime (p := 3) (by norm_num) (by norm_num)
  rw [v]
  norm_num

/-- 51 runs, 49 columns: `R_3 = -1`. -/
theorem Rp_51 : Rp 3 51 49 = -1 := by
  have hsq : IsSquare ((44200 : ℤ) : ℚ_[3]) :=
    isSquare_odd_of_mod (by norm_num) (by norm_num)
  rw [Rp_eq 3 51 49 (by norm_num), ite_eq_left (by norm_num), ite_eq_right (by norm_num), colN_51,
    hZ_left_isSquare (by norm_num) (by norm_num) hsq]
  have e : ((51 : ℕ) : ℤ) = 3 * 17 := by norm_num
  rw [e, hZ_mul_left (by norm_num) (by norm_num) (by norm_num),
    hZ_symm (a := 3) (b := -1) (by norm_num) (by norm_num),
    hZ_odd_units (u := 17) (v := -1) (by norm_num) (by norm_num) (by norm_num)]
  have v : hZ 3 (-1) 3 = -1 := hZ_neg_one_prime (p := 3) (by norm_num) (by norm_num)
  rw [v]
  norm_num

/-- 35 runs, 33 columns: `R_5 = -1`. -/
theorem Rp_35 : Rp 5 35 33 = -1 := by
  have h50 : (5 : ℤ) ≠ 0 := by norm_num
  -- `2856 ≡ 1 (mod 5)` and `-1 ≡ 2² (mod 5)` are squares in `ℚ_5`
  have hsq1 : IsSquare ((2856 : ℤ) : ℚ_[5]) :=
    isSquare_odd_of_sq_mod (r := 1) (by norm_num) (by norm_num) (by norm_num)
  have hsq2 : IsSquare ((-1 : ℤ) : ℚ_[5]) :=
    isSquare_odd_of_sq_mod (r := 2) (by norm_num) (by norm_num) (by norm_num)
  rw [Rp_eq 5 35 33 (by norm_num), ite_eq_left (by norm_num), ite_eq_right (by norm_num), colN_35]
  have e1 : (14280 : ℤ) = 5 * 2856 := by norm_num
  have e2 : (-((35 : ℕ) : ℤ)) = 5 * (-7) := by norm_num
  have e3 : ((35 : ℕ) : ℤ) = 5 * 7 := by norm_num
  rw [e1, e2, e3, hZ_mul_left h50 (by norm_num) (by norm_num),
    hZ_left_isSquare (a := 2856) (by norm_num) (by norm_num) hsq1,
    hZ_mul_right h50 h50 (by norm_num), hZ_mul_left h50 (by norm_num) (by norm_num),
    hZ_right_isSquare (b := -1) h50 (by norm_num) hsq2,
    hZ_right_isSquare (b := -1) (by norm_num) (by norm_num) hsq2]
  -- `(5, 5)_5 = (5, -1)_5 = 1` and `(5, -7)_5 = (-7 / 5) = -1`
  have v1 : hZ 5 5 5 = 1 := by
    have h1 : hZ 5 5 5 = hZ 5 5 (-1) := by
      have h2 := (hilb_isSymbol 5).self_eq_neg_one (cast_ne (p := 5) h50)
      unfold hZ
      rw [Int.cast_neg, Int.cast_one]
      exact h2
    rw [h1]
    exact hZ_right_isSquare h50 (by norm_num) hsq2
  have v2 : hZ 5 5 (-7) = -1 := by
    rw [hZ_symm h50 (by norm_num)]
    have h1 : hZ 5 (-7) 5 = legendreSym 5 (-7) := by
      have h2 := hilb_odd_unit_prime (p := 5) (by norm_num) (u := -7) (by norm_num)
      unfold hZ
      rw [Int.cast_ofNat]
      rw [Nat.cast_ofNat] at h2
      exact h2
    rw [h1, legendreSym.eq_neg_one_iff]
    have h2 : ((-7 : ℤ) : ZMod 5) = 3 := by decide
    rw [h2]
    rintro ⟨r, hr⟩
    revert r
    decide
  rw [v1, v2]
  norm_num

theorem no_olh_33_31 (rows : List (List Int)) : ¬ OLH.IsOLH 33 31 rows := by
  intro h
  have h1 := ((hasse_condition h (by norm_num)).2 3).2.1 (by norm_num)
  rw [Rp_33] at h1
  exact absurd h1 (by norm_num)

theorem no_olh_35_33 (rows : List (List Int)) : ¬ OLH.IsOLH 35 33 rows := by
  intro h
  have h1 := ((hasse_condition h (by norm_num)).2 5).2.1 (by norm_num)
  rw [Rp_35] at h1
  exact absurd h1 (by norm_num)

theorem no_olh_51_49 (rows : List (List Int)) : ¬ OLH.IsOLH 51 49 rows := by
  intro h
  have h1 := ((hasse_condition h (by norm_num)).2 3).2.1 (by norm_num)
  rw [Rp_51] at h1
  exact absurd h1 (by norm_num)

/-! ## Table 2: the upper bounds for the odd run sizes from 5 to 61 -/

/-- The upper bounds of Table 2 of the paper for the odd run sizes 5, 7, …, 61. -/
def oddBounds : List ℕ :=
  [2, 3, 7, 9, 9, 11, 13, 16, 17, 19, 24, 25, 26, 27, 30, 32, 33, 35, 37, 40, 41, 43, 48, 48,
    50, 51, 55, 57, 57]

/-- The bound of Theorem 1 (b) is the bound of Table 2, except for 33, 35 and 51 runs, where
Table 2 has one less. -/
theorem oddBounds_eq : (List.range 29).map (fun i => oddBound (2 * i + 5)) =
    [2, 3, 7, 9, 9, 11, 13, 16, 17, 19, 24, 25, 26, 27, 31, 33, 33, 35, 37, 40, 41, 43, 48, 49,
      50, 51, 55, 57, 57] := by
  decide

/-- **Table 2, odd run sizes.** A design with `n = 2 i + 5 ≤ 61` runs has at most
`oddBounds[i]` columns. -/
theorem odd_bound_upto_61 {i k : ℕ} {D : List (List Int)} (hi : i < 29)
    (h : OLH.IsOLH (2 * i + 5) k D) : k ≤ oddBounds.getD i 0 := by
  have hb := odd_bound (by omega) (by omega) h
  have ht := oddBounds_eq
  by_cases h33 : i = 14
  · subst h33
    have := lt_of_no_olh (fun ⟨D', h'⟩ => no_olh_33_31 D' h') h
    exact Nat.lt_succ_iff.mp this
  by_cases h35 : i = 15
  · subst h35
    have := lt_of_no_olh (fun ⟨D', h'⟩ => no_olh_35_33 D' h') h
    exact Nat.lt_succ_iff.mp this
  by_cases h51 : i = 23
  · subst h51
    have := lt_of_no_olh (fun ⟨D', h'⟩ => no_olh_51_49 D' h') h
    exact Nat.lt_succ_iff.mp this
  have hc : oddBound (2 * i + 5) = oddBounds.getD i 0 := by
    have hall : ∀ j, j < 29 → j ≠ 14 → j ≠ 15 → j ≠ 23 →
        oddBound (2 * j + 5) = oddBounds.getD j 0 := by decide
    exact hall i hi h33 h35 h51
  rw [← hc]
  exact hb

/-! ## The exact values for 5, 7 and 29 runs -/

/-- 5 runs, 2 columns. -/
def d5 : List (List Int) := [[-4, -4], [-2, 4], [0, 2], [2, 0], [4, -2]]

/-- 7 runs, 3 columns. -/
def d7 : List (List Int) :=
  [[-6, -6, -4], [-4, 0, 6], [-2, 4, 2], [0, 6, -2], [2, 2, -6], [4, -2, 4], [6, -4, 0]]

theorem olh_5_2 : OLH.IsOLH 5 2 d5 := by unfold OLH.IsOLH; decide +kernel

theorem olh_7_3 : OLH.IsOLH 7 3 d7 := by unfold OLH.IsOLH; decide +kernel

/-- `k*(5) = 2`. -/
theorem kstar_5 : (∃ D : List (List Int), OLH.IsOLH 5 2 D) ∧
    ∀ (k : ℕ) (D : List (List Int)), OLH.IsOLH 5 k D → k ≤ 2 :=
  ⟨⟨d5, olh_5_2⟩, fun _ _ h => odd_bound_upto_61 (i := 0) (by norm_num) h⟩

/-- `k*(7) = 3`. -/
theorem kstar_7 : (∃ D : List (List Int), OLH.IsOLH 7 3 D) ∧
    ∀ (k : ℕ) (D : List (List Int)), OLH.IsOLH 7 k D → k ≤ 3 :=
  ⟨⟨d7, olh_7_3⟩, fun _ _ h => odd_bound_upto_61 (i := 1) (by norm_num) h⟩

end OLHForms
