import MathlibExt.NumberTheory.Padics.HilbertSymbol.Bilinear
import OLH_symbol

/-!
# The Hilbert symbol of two `p`-adic numbers, and its values

`hilb p a b` is the Hilbert symbol `(a, b)_p` of two `p`-adic numbers: `+1` if
`a x² + b y² = z²` has a solution in the `p`-adic numbers other than `x = y = z = 0`, and `-1`
otherwise (`hilb_eq_one_iff`).  It is the symbol `padicHilbertSymbol` of the library
`MathlibExt` of the ATLAS project, extended by the value `1` when `a` or `b` is zero.

* `hilb_isSymbol`: the five properties of a symbol (`OLH_symbol.lean`).  Multiplicativity is
  `padicHilbertSymbol.mul_right` of `MathlibExt` (Serre, *A Course in Arithmetic*,
  Chapter III, Theorem 2).
* The local rules of Appendix C of the paper, for integer arguments:
  `hilb_odd_units`, `hilb_odd_unit_prime` (odd `p`), `hilb_two_units`, `hilb_two_unit_two`
  (`p = 2`), and the squares `isSquare_two_of_mod_eight`, `isSquare_odd_of_mod`.
  They are read off the formulas `padicHilbertSymbol.eq_formula_of_ne_two` and
  `padicHilbertSymbol.eq_formula_two` of `MathlibExt` (Serre, Chapter III, Theorem 1).

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

open OLHHasse

namespace OLHTheorem2

/-! ## The Hilbert symbol of two `p`-adic numbers -/

open Classical in
/-- The Hilbert symbol `(a, b)_p`, with the value `1` if `a` or `b` is zero. -/
noncomputable def hilb (p : ℕ) [Fact p.Prime] (a b : ℚ_[p]) : ℤ :=
  if hab : a ≠ 0 ∧ b ≠ 0 then
    padicHilbertSymbol p (Units.mk0 a hab.1) (Units.mk0 b hab.2)
  else 1

variable {p : ℕ} [Fact p.Prime]

theorem hilb_eq {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilb p a b = padicHilbertSymbol p (Units.mk0 a ha) (Units.mk0 b hb) := by
  unfold hilb
  rw [dif_pos ⟨ha, hb⟩]

/-- The definition of the paper: `(a, b)_p = 1` exactly when `a x² + b y² = z²` has a
non-zero solution. -/
theorem hilb_eq_one_iff {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilb p a b = 1 ↔
      ∃ z x y : ℚ_[p], ¬(z = 0 ∧ x = 0 ∧ y = 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 := by
  rw [hilb_eq ha hb]
  unfold padicHilbertSymbol
  rw [hilbertSymbol.eq_one_iff_exists_ternary_eq_zero (two_ne_zero)]
  simp only [Units.val_mk0]
  constructor
  · rintro ⟨z, x, y, hne, h⟩
    exact ⟨z, x, y, hne, by linear_combination -h⟩
  · rintro ⟨z, x, y, hne, h⟩
    exact ⟨z, x, y, hne, by linear_combination -h⟩

theorem hilb_eq_one_or (a b : ℚ_[p]) : hilb p a b = 1 ∨ hilb p a b = -1 := by
  unfold hilb
  split_ifs with hab
  · exact padicHilbertSymbol.eq_one_or_neg_one _ _
  · exact Or.inl rfl

/-- The Hilbert symbol has the five properties of a symbol. -/
theorem hilb_isSymbol (p : ℕ) [Fact p.Prime] : IsSymbol (hilb p) where
  sq_eq_one := by
    intro a b _ _
    rcases hilb_eq_one_or a b with h | h <;> rw [h] <;> norm_num
  symm := by
    intro a b ha hb
    rw [hilb_eq ha hb, hilb_eq hb ha]
    exact hilbertSymbol.comm _ _
  mul_right := by
    intro a b c ha hb hc
    rw [hilb_eq ha (mul_ne_zero hb hc), hilb_eq ha hb, hilb_eq ha hc,
      ← padicHilbertSymbol.mul_right]
    congr 1
    exact Units.ext rfl
  self_neg := by
    intro a ha
    rw [hilb_eq ha (neg_ne_zero.mpr ha), padicHilbertSymbol.eq_one_iff]
    refine ⟨(1 + a⁻¹) / 2, (1 - a⁻¹) / 2, ?_⟩
    simp only [Units.val_mk0]
    have key : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    linear_combination key
  one_sub := by
    intro a ha ha1
    rw [hilb_eq ha (sub_ne_zero.mpr (Ne.symm ha1)), padicHilbertSymbol.eq_one_iff]
    refine ⟨1, 1, ?_⟩
    simp only [Units.val_mk0]
    ring

/-! ## Integers that are units of `ℤ_p` -/

theorem isUnit_intCast {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) : IsUnit (m : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have h1 := PadicInt.norm_le_one (m : ℤ_[p])
  have h2 : ¬ ‖(m : ℤ_[p])‖ < 1 := fun h => hm ((PadicInt.norm_int_lt_one_iff_dvd m).mp h)
  exact le_antisymm h1 (not_lt.mp h2)

theorem intCast_ne_zero {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) : (m : ℚ_[p]) ≠ 0 := by
  apply Int.cast_ne_zero.mpr
  rintro rfl
  exact hm (dvd_zero _)

theorem unit_coe {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) :
    ((((isUnit_intCast hm).unit : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = (m : ℚ_[p]) := by
  rw [IsUnit.unit_spec, PadicInt.coe_intCast]

/-! ## Odd primes -/

/-- For an odd prime `p` and integers `u`, `v` prime to `p`: `(u, v)_p = 1`. -/
theorem hilb_odd_units (hp2 : p ≠ 2) {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v) :
    hilb p (u : ℚ_[p]) (v : ℚ_[p]) = 1 := by
  have hu0 := intCast_ne_zero hu
  have hv0 := intCast_ne_zero hv
  have key := padicHilbertSymbol.eq_formula_of_ne_two hp2 (Units.mk0 _ hu0) (Units.mk0 _ hv0)
    0 0 (isUnit_intCast hu).unit (isUnit_intCast hv).unit
    (by rw [Units.val_mk0, zpow_zero, one_mul, unit_coe hu])
    (by rw [Units.val_mk0, zpow_zero, one_mul, unit_coe hv])
  rw [hilb_eq hu0 hv0, key]
  simp

/-- For an odd prime `p` and an integer `u` prime to `p`: `(u, p)_p` is the Legendre symbol
of `u`. -/
theorem hilb_odd_unit_prime (hp2 : p ≠ 2) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    hilb p (u : ℚ_[p]) (p : ℚ_[p]) = legendreSym p u := by
  have hu0 := intCast_ne_zero hu
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have key := padicHilbertSymbol.eq_formula_of_ne_two hp2 (Units.mk0 _ hu0) (Units.mk0 _ hp0)
    0 1 (isUnit_intCast hu).unit 1
    (by rw [Units.val_mk0, zpow_zero, one_mul, unit_coe hu])
    (by rw [Units.val_mk0, zpow_one, Units.val_one, PadicInt.coe_one, mul_one])
  rw [hilb_eq hu0 hp0, key, IsUnit.unit_spec, map_intCast]
  have e : legendreSym p (((u : ZMod p).val : ℕ) : ℤ) = legendreSym p u := by
    unfold legendreSym
    congr 1
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e]
  simp

/-- For a prime `p ≡ 3 (mod 4)` and an integer `u ≡ -1 (mod p)`: `(u, p)_p = -1`. -/
theorem hilb_neg_one_prime (hp4 : p % 4 = 3) {u : ℤ} (hu : (p : ℤ) ∣ u + 1) :
    hilb p (u : ℚ_[p]) (p : ℚ_[p]) = -1 := by
  have hp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hpu : ¬ (p : ℤ) ∣ u := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hu h
      simpa using this
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] at h2
    exact hp.one_lt.ne' h2
  rw [hilb_odd_unit_prime hp2 hpu, legendreSym.eq_neg_one_iff]
  have e : (u : ZMod p) = -1 := by
    have h0 : ((u + 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hu
    rw [Int.cast_add, Int.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [e, ZMod.exists_sq_eq_neg_one_iff]
  omega

/-- For an odd prime `p`, an integer `u ≡ r² (mod p)` with `r` prime to `p` is a square in
the `p`-adic numbers. -/
theorem isSquare_odd_of_sq_mod (hp2 : p ≠ 2) {u r : ℤ} (hr : ¬ (p : ℤ) ∣ r)
    (hu : (p : ℤ) ∣ u - r * r) : IsSquare (u : ℚ_[p]) := by
  have hr0 : (r : ZMod p) ≠ 0 := fun h0 => hr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have e : PadicInt.toZMod (u : ℤ_[p]) = (r : ZMod p) * (r : ZMod p) := by
    rw [map_intCast]
    have h0 : ((u - r * r : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hu
    rw [Int.cast_sub, Int.cast_mul] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨s, hs⟩ := PadicInt.isSquare_of_isSquare_toZMod hp2 (w := (u : ℤ_[p]))
    (by rw [e]; exact mul_ne_zero hr0 hr0) (by rw [e]; exact ⟨_, rfl⟩)
  exact ⟨(s : ℚ_[p]), by rw [← PadicInt.coe_mul, ← hs, PadicInt.coe_intCast]⟩

/-- For an odd prime `p`, an integer `u ≡ 1 (mod p)` is a square in the `p`-adic numbers. -/
theorem isSquare_odd_of_mod (hp2 : p ≠ 2) {u : ℤ} (hu : (p : ℤ) ∣ u - 1) :
    IsSquare (u : ℚ_[p]) := by
  apply isSquare_odd_of_sq_mod hp2 (r := 1)
  · intro h
    have h2 := Int.natAbs_dvd_natAbs.mpr h
    simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] at h2
    exact (Fact.out : p.Prime).one_lt.ne' h2
  · rw [mul_one]; exact hu

/-! ## The prime 2 -/

theorem val_mod_eight (u : ℤ) : (((u : ZMod (2 ^ 3)).val : ℕ) : ℤ) = u % 8 := by
  rw [ZMod.val_intCast]
  norm_num

/-- The formula for `(u, 2^β v)_2`, for odd integers `u`, `v`. -/
theorem hilb_two_formula {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) (β : ℕ) :
    hilb 2 (u : ℚ_[2]) (2 ^ β * (v : ℚ_[2])) =
      (-1) ^ (((u : ZMod (2 ^ 3)).val - 1) / 2 * (((v : ZMod (2 ^ 3)).val - 1) / 2) +
        0 * (((v : ZMod (2 ^ 3)).val ^ 2 - 1) / 8) +
        β * (((u : ZMod (2 ^ 3)).val ^ 2 - 1) / 8)) := by
  have hu2 : ¬ ((2 : ℕ) : ℤ) ∣ u := by
    intro h; have := Int.emod_eq_zero_of_dvd h; omega
  have hv2 : ¬ ((2 : ℕ) : ℤ) ∣ v := by
    intro h; have := Int.emod_eq_zero_of_dvd h; omega
  have hu0 : (u : ℚ_[2]) ≠ 0 := intCast_ne_zero hu2
  have hv0 : (v : ℚ_[2]) ≠ 0 := intCast_ne_zero hv2
  have hb0 : (2 : ℚ_[2]) ^ β * (v : ℚ_[2]) ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hv0
  have key := padicHilbertSymbol.eq_formula_two (Units.mk0 _ hu0) (Units.mk0 _ hb0)
    0 β (isUnit_intCast hu2).unit (isUnit_intCast hv2).unit
    (by rw [Units.val_mk0, zpow_zero, one_mul, unit_coe hu2])
    (by rw [Units.val_mk0, zpow_natCast, unit_coe hv2])
  rw [hilb_eq hu0 hb0, key]
  simp only [IsUnit.unit_spec, map_intCast, Int.natAbs_zero, Int.natAbs_natCast]

/-- For odd integers `u`, `v`: `(u, v)_2 = -1` exactly when `u ≡ v ≡ 3 (mod 4)`. -/
theorem hilb_two_units {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    hilb 2 (u : ℚ_[2]) (v : ℚ_[2]) = if u % 4 = 3 ∧ v % 4 = 3 then -1 else 1 := by
  have key := hilb_two_formula hu hv 0
  rw [pow_zero, one_mul] at key
  rw [key]
  have hU := val_mod_eight u
  have hV := val_mod_eight v
  have hU' : (u : ZMod (2 ^ 3)).val = 1 ∨ (u : ZMod (2 ^ 3)).val = 3 ∨
      (u : ZMod (2 ^ 3)).val = 5 ∨ (u : ZMod (2 ^ 3)).val = 7 := by omega
  have hV' : (v : ZMod (2 ^ 3)).val = 1 ∨ (v : ZMod (2 ^ 3)).val = 3 ∨
      (v : ZMod (2 ^ 3)).val = 5 ∨ (v : ZMod (2 ^ 3)).val = 7 := by omega
  rcases hU' with h1 | h1 | h1 | h1 <;> rcases hV' with h2 | h2 | h2 | h2 <;>
    rw [h1] at hU <;> rw [h2] at hV <;> rw [h1, h2] <;> split_ifs with hc <;>
    first
      | (exfalso; omega)
      | norm_num

/-- For an odd integer `u`: `(u, 2)_2 = -1` exactly when `u ≡ 3` or `5 (mod 8)`. -/
theorem hilb_two_unit_two {u : ℤ} (hu : u % 2 = 1) :
    hilb 2 (u : ℚ_[2]) (2 : ℚ_[2]) = if u % 8 = 3 ∨ u % 8 = 5 then -1 else 1 := by
  have key := hilb_two_formula hu (by norm_num : (1 : ℤ) % 2 = 1) 1
  have hV1 : ((1 : ℤ) : ZMod (2 ^ 3)).val = 1 := by
    have h0 := val_mod_eight 1
    omega
  rw [hV1, pow_one, Int.cast_one, mul_one] at key
  rw [key]
  have hU := val_mod_eight u
  have hU' : (u : ZMod (2 ^ 3)).val = 1 ∨ (u : ZMod (2 ^ 3)).val = 3 ∨
      (u : ZMod (2 ^ 3)).val = 5 ∨ (u : ZMod (2 ^ 3)).val = 7 := by omega
  rcases hU' with h1 | h1 | h1 | h1 <;>
    rw [h1] at hU <;> rw [h1] <;> split_ifs with hc <;>
    first
      | (exfalso; omega)
      | norm_num

/-- An integer `u ≡ 1 (mod 8)` is a square in the 2-adic numbers. -/
theorem isSquare_two_of_mod_eight {u : ℤ} (hu : u % 8 = 1) : IsSquare (u : ℚ_[2]) := by
  have e : PadicInt.toZModPow 3 (u : ℤ_[2]) = 1 := by
    rw [map_intCast]
    have h0 : ((u : ℤ) : ZMod (2 ^ 3)) = ((1 : ℤ) : ZMod (2 ^ 3)) := by
      rw [ZMod.intCast_eq_intCast_iff']
      norm_num
      exact hu
    rw [h0, Int.cast_one]
  obtain ⟨s, hs⟩ := PadicInt.isSquare_of_toZModPow_three_eq_one e
  exact ⟨(s : ℚ_[2]), by rw [← PadicInt.coe_mul, ← hs, PadicInt.coe_intCast]⟩

end OLHTheorem2
