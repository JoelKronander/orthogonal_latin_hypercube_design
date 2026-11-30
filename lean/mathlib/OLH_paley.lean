import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import OLH_cube
import OLH_tournament

/-!
# Paley tournaments and the arrays of Lemma 2 over a finite field

For a finite field `F` with `q ≡ 3 (mod 4)` elements:

* `paley_isDRT`: the matrix `S x j = χ(j - x)`, `χ` the quadratic character, is the matrix of a
  doubly regular tournament of order `q` (`OLHTour.IsDRT`).  The inner product of two columns
  is the sum `Σ_z χ(z) χ(z + c) = -1` for `c ≠ 0` (`jacobsthal`).
* `oaF_isOA`: the rows `(x + c y)_c, y` over all `(x, y)` form an orthogonal array of strength
  two with `q²` rows, `q + 1` columns and `q` symbols (`OLH.IsOA`), for every finite field.
  With Lemma 2 (`OLH.exists_of_oa`) this gives an orthogonal Latin hypercube with `q²` runs
  and `q` columns when `q` is odd (`exists_olh_sq`).

The elements of `F` are numbered by a bijection `κ : F ≃ Fin q`.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHTour

open Finset OLH

section paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `Σ_z χ(z) χ(z + c) = -1` for `c ≠ 0`. -/
theorem jacobsthal (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ z : F, quadraticChar F z * quadraticChar F (z + c) = -1 := by
  have h1 : ∀ z : F, quadraticChar F z * quadraticChar F (z + c) =
      quadraticChar F (1 + c * z⁻¹) - (if z = 0 then 1 else 0) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp
    · have e : z + c = z * (1 + c * z⁻¹) := by
        field_simp
      have hsq := quadraticChar_sq_one hz
      rw [e, map_mul, ← mul_assoc, ← pow_two, hsq, one_mul]
      simp [hz]
  rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_sub_distrib]
  have h2 : ∑ z : F, quadraticChar F (1 + c * z⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    let φ : F ≃ F :=
      ⟨fun z => 1 + c * z⁻¹, fun u => ((u - 1) / c)⁻¹,
        fun z => by
          show ((1 + c * z⁻¹ - 1) / c)⁻¹ = z
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc, inv_inv],
        fun u => by
          show 1 + c * (((u - 1) / c)⁻¹)⁻¹ = u
          rw [inv_inv, mul_div_cancel₀ _ hc]
          ring⟩
    exact Equiv.sum_comp φ (fun u => quadraticChar F u)
  rw [h2]
  simp

/-- The element of `F` with the number `i`. -/
noncomputable def elt (κ : F ≃ Fin (Fintype.card F)) (i : ℕ) : F :=
  if h : i < Fintype.card F then κ.symm ⟨i, h⟩ else 0

omit [DecidableEq F] in
theorem elt_inj (κ : F ≃ Fin (Fintype.card F)) {i j : ℕ} (hi : i < Fintype.card F)
    (hj : j < Fintype.card F) (h : elt κ i = elt κ j) : i = j := by
  unfold elt at h
  rw [dite_eq_left hi, dite_eq_left hj] at h
  exact congrArg Fin.val (κ.symm.injective h)

omit [DecidableEq F] in
theorem sum_elt (κ : F ≃ Fin (Fintype.card F)) (g : F → ℤ) :
    ∑ x ∈ range (Fintype.card F), g (elt κ x) = ∑ y : F, g y := by
  rw [← Fin.sum_univ_eq_sum_range (fun x => g (elt κ x)) (Fintype.card F),
    ← Equiv.sum_comp κ.symm g]
  apply Finset.sum_congr rfl
  intro i _
  unfold elt
  rw [dite_eq_left i.isLt]

/-- **The Paley tournament.** -/
theorem paley_isDRT (hq : Fintype.card F % 4 = 3) (κ : F ≃ Fin (Fintype.card F)) :
    IsDRT (Fintype.card F) (fun x j => quadraticChar F (elt κ j - elt κ x)) := by
  have hF : ringChar F ≠ 2 := by
    intro h2
    have := FiniteField.even_card_iff_char_two.mp h2
    omega
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_three_mod_four hq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    show quadraticChar F (elt κ x - elt κ x) = 0
    rw [sub_self, quadraticChar_zero]
  · intro x j hx hj hxj
    show quadraticChar F (elt κ j - elt κ x) = 1 ∨ quadraticChar F (elt κ j - elt κ x) = -1
    apply quadraticChar_dichotomy
    intro h0
    exact hxj (elt_inj κ hx hj (sub_eq_zero.mp h0).symm)
  · intro x j _ _
    show quadraticChar F (elt κ x - elt κ j) = -quadraticChar F (elt κ j - elt κ x)
    have e : elt κ x - elt κ j = (-1) * (elt κ j - elt κ x) := by ring
    rw [e, map_mul, hneg]
    ring
  · intro j _
    show ∑ x ∈ range (Fintype.card F), quadraticChar F (elt κ j - elt κ x) = 0
    rw [sum_elt κ (fun y => quadraticChar F (elt κ j - y)), ← quadraticChar_sum_zero hF]
    exact Equiv.sum_comp
      (⟨fun y => elt κ j - y, fun y => elt κ j - y, fun y => sub_sub_cancel _ _,
        fun y => sub_sub_cancel _ _⟩ : F ≃ F) (fun u => quadraticChar F u)
  · intro i j hi hj hij
    show ∑ x ∈ range (Fintype.card F),
      quadraticChar F (elt κ i - elt κ x) * quadraticChar F (elt κ j - elt κ x) = -1
    rw [sum_elt κ (fun y => quadraticChar F (elt κ i - y) * quadraticChar F (elt κ j - y))]
    have hc : elt κ j - elt κ i ≠ 0 := fun h0 => hij (elt_inj κ hi hj (sub_eq_zero.mp h0).symm)
    rw [← jacobsthal hF hc]
    have hre := Equiv.sum_comp
      (⟨fun y => elt κ i - y, fun y => elt κ i - y, fun y => sub_sub_cancel _ _,
        fun y => sub_sub_cancel _ _⟩ : F ≃ F)
      (fun z => quadraticChar F z * quadraticChar F (z + (elt κ j - elt κ i)))
    rw [← hre]
    apply Finset.sum_congr rfl
    intro y _
    show quadraticChar F (elt κ i - y) * quadraticChar F (elt κ j - y) =
      quadraticChar F (elt κ i - y) * quadraticChar F (elt κ i - y + (elt κ j - elt κ i))
    have e : elt κ i - y + (elt κ j - elt κ i) = elt κ j - y := by ring
    rw [e]

/-! ## The orthogonal array of a field -/

/-- The number of an element of `F`. -/
def idx (κ : F ≃ Fin (Fintype.card F)) (y : F) : ℕ := (κ y : ℕ)

omit [Field F] [DecidableEq F] in
theorem idx_lt (κ : F ≃ Fin (Fintype.card F)) (y : F) : idx κ y < Fintype.card F := (κ y).isLt

omit [Field F] [DecidableEq F] in
theorem idx_inj (κ : F ≃ Fin (Fintype.card F)) {y y' : F} (h : idx κ y = idx κ y') : y = y' :=
  κ.injective (Fin.ext h)

/-- Row `i = (x, y)`: the symbol `x + c_j y` in column `j < q`, and `y` in column `q`. -/
noncomputable def oaF (κ : F ≃ Fin (Fintype.card F)) (i j : ℕ) : ℕ :=
  if j < Fintype.card F then
    idx κ (elt κ (i / Fintype.card F) + elt κ j * elt κ (i % Fintype.card F))
  else idx κ (elt κ (i % Fintype.card F))

omit [DecidableEq F] in
theorem oaF_lt (κ : F ≃ Fin (Fintype.card F)) (i j : ℕ) : oaF κ i j < Fintype.card F := by
  unfold oaF
  split_ifs <;> exact idx_lt κ _

omit [DecidableEq F] in
theorem oaF_isOA (κ : F ≃ Fin (Fintype.card F)) :
    IsOA (Fintype.card F) (Fintype.card F + 1) (oaF κ) := by
  have hq0 : 0 < Fintype.card F := Fintype.card_pos
  refine ⟨fun i _ j _ => oaF_lt κ i j, ?_⟩
  intro j₁ h₁ j₂ h₂ hne
  apply perm_range_of_inj
  · intro i _
    exact digit_lt (oaF_lt κ i j₁) (oaF_lt κ i j₂)
  · intro i i' hi hi' h
    have d1 : oaF κ i j₁ = oaF κ i' j₁ := by
      have h' := congrArg (fun n => n / Fintype.card F) h
      simp only [digit_div (oaF_lt κ i j₂), digit_div (oaF_lt κ i' j₂)] at h'
      exact h'
    have d2 : oaF κ i j₂ = oaF κ i' j₂ := by
      have h' := congrArg (fun n => n % Fintype.card F) h
      simp only [digit_mod (oaF_lt κ i j₂), digit_mod (oaF_lt κ i' j₂)] at h'
      exact h'
    have hx : elt κ (i / Fintype.card F) = elt κ (i' / Fintype.card F) ∧
        elt κ (i % Fintype.card F) = elt κ (i' % Fintype.card F) := by
      unfold oaF at d1 d2
      by_cases c1 : j₁ < Fintype.card F
      · by_cases c2 : j₂ < Fintype.card F
        · simp only [c1, ↓reduceIte] at d1
          simp only [c2, ↓reduceIte] at d2
          have f1 := idx_inj κ d1
          have f2 := idx_inj κ d2
          have hcne : elt κ j₁ ≠ elt κ j₂ := fun h => hne (elt_inj κ c1 c2 h)
          have hy : elt κ (i % Fintype.card F) = elt κ (i' % Fintype.card F) := by
            have h0 : (elt κ j₁ - elt κ j₂) *
                (elt κ (i % Fintype.card F) - elt κ (i' % Fintype.card F)) = 0 := by
              linear_combination f1 - f2
            rcases mul_eq_zero.mp h0 with z | z
            · exact absurd (sub_eq_zero.mp z) hcne
            · exact sub_eq_zero.mp z
          refine ⟨?_, hy⟩
          rw [hy] at f1
          exact add_right_cancel f1
        · simp only [c1, ↓reduceIte] at d1
          simp only [c2, ↓reduceIte] at d2
          have f1 := idx_inj κ d1
          have hy := idx_inj κ d2
          refine ⟨?_, hy⟩
          rw [hy] at f1
          exact add_right_cancel f1
      · have c2 : j₂ < Fintype.card F := by omega
        simp only [c1, ↓reduceIte] at d1
        simp only [c2, ↓reduceIte] at d2
        have hy := idx_inj κ d1
        have f2 := idx_inj κ d2
        refine ⟨?_, hy⟩
        rw [hy] at f2
        exact add_right_cancel f2
    have e1 : i / Fintype.card F = i' / Fintype.card F :=
      elt_inj κ (Nat.div_lt_of_lt_mul hi) (Nat.div_lt_of_lt_mul hi') hx.1
    have e2 : i % Fintype.card F = i' % Fintype.card F :=
      elt_inj κ (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0) hx.2
    rw [← Nat.div_add_mod i (Fintype.card F), ← Nat.div_add_mod i' (Fintype.card F), e1, e2]

omit [DecidableEq F] in
/-- Lemma 2 over a field with an odd number `q` of elements: `q` orthogonal columns for `q²` runs. -/
theorem exists_olh_sq (κ : F ≃ Fin (Fintype.card F)) (hodd : Fintype.card F % 2 = 1) :
    ∃ D : List (List ℤ), IsOLH (Fintype.card F * Fintype.card F) (Fintype.card F) D :=
  exists_fewer (by omega) (exists_of_oa ⟨oaF κ, oaF_isOA κ⟩)

end paley

end OLHTour
