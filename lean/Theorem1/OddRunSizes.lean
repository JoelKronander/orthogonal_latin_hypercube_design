import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Lemmas
import Theorem1.Proposition5
import Theorem1.Saturated
import Theorem1.SumOfTwoSquares
import Theorem1.SaturatedOdd
import Theorem1.NineteenMod24

/-!
# The odd run sizes: Theorem 1 (b) as one bound, three more run sizes, and Table 2

Theorem 1 (b) is proved without Proposition 5, in `Theorem1/SaturatedOdd.lean` (`n − 1` columns),
`Theorem1/FiveModEight.lean`, `Theorem1/ThreeSquares.lean`, `Theorem1/ClassesMod24.lean` and
`Theorem1/NineteenMod24.lean`.  This file collects it and applies Proposition 5 (`hasse_condition`) at
three run sizes.

* `odd_bound`: Theorem 1 (b) as one bound `oddBound n` for an odd run size `n ≥ 3`;
* `no_olh_33_31`, `no_olh_35_33`, `no_olh_51_49`: the three run sizes of Appendix B at which
  Proposition 5 gives one less than Theorem 1 (b).  Here `R_p` is evaluated with the symbol `hZ p a b`
  of two integers (`Rp_eq`);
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
      · exact OLHCancel.no_olh_seven_mod_eight_three h1 D' h'
      · exact OLHCancel.no_olh_plus_three h1 D' h'
    have := lt_of_no_olh hno h
    omega
  · have hno : ¬ ∃ D : List (List Int), OLH.IsOLH n (n - 2) D := by
      rintro ⟨D', h'⟩
      rcases h2 with h2 | h2
      · exact OLHCancel.no_olh_five_mod_eight_two h2 D' h'
      · exact OLHCancel.no_olh_nineteen_two h2 D' h'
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
