import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.IsPrimePow
import OLH_lemma1_array

/-!
# Lemma 1

**Lemma 1** (`lemma1`).  Let `q` be a prime power and `d ≥ 1`, and put `N = (q^d - 1)/(q - 1)`.
An orthogonal Latin hypercube with `q` runs and `p` columns gives one with `q^d` runs and
`⌊N/d⌋ · p` columns.  So `k*(q^d) ≥ ⌊N/d⌋ · k*(q)`.

The proof is the one of the paper.  `F` is a field with `q^d` elements over a field `K` with
`q` elements, `a` generates the multiplicative group of `F`, and `lam : F → K` is a non-zero
`K`-linear map.  The columns of symbols are `x ↦ lam (a^e x)` for `e < ⌊N/d⌋ d`.

* Two of them are linearly independent, because `a^(e - e')` is not in `K` for
  `0 < e - e' < N`; so the pair is onto `K × K` and every pair of symbols occurs equally
  often (`sum_comp_surj`).
* `1, a, …, a^(d-1)` span `F` over `K` (`eq_zero_of_pow`), so `d` consecutive columns separate
  the elements of `F`.

`array_isOLH` (`OLH_lemma1_array.lean`) turns these columns into the design.  The fields are
Mathlib's `GaloisField p n` and `FiniteField.Extension`.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHLemma1

open Finset OLH

/-! ## Sums along a surjective additive map -/

/-- A surjective additive map between finite groups takes every value equally often. -/
theorem sum_comp_surj {G H : Type*} [AddGroup G] [Fintype G] [AddMonoid H] [Fintype H]
    [DecidableEq H] (T : G →+ H) (hT : Function.Surjective T) (Φ : H → ℤ)
    (hΦ : ∑ y, Φ y = 0) : ∑ x, Φ (T x) = 0 := by
  rw [Finset.sum_comp Φ T, Finset.image_univ_of_surjective hT]
  have hc : ∀ y ∈ (Finset.univ : Finset H),
      #{a ∈ (Finset.univ : Finset G) | T a = y} • Φ y =
        #{a ∈ (Finset.univ : Finset G) | T a = 0} • Φ y := by
    intro y _
    rw [AddMonoidHom.card_fiber_eq_of_mem_range T (hT y) (hT 0)]
  rw [Finset.sum_congr rfl hc, ← Finset.smul_sum, hΦ, smul_zero]

section field

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

omit [Fintype K] [Fintype F] in
/-- A non-zero linear map does not vanish on a non-zero multiple of the field. -/
theorem eq_zero_of_forall_mul {lam : F →ₗ[K] K} (hlam : lam ≠ 0) {w : F}
    (hw : ∀ x, lam (w * x) = 0) : w = 0 := by
  by_contra h0
  apply hlam
  apply LinearMap.ext
  intro v
  have h := hw (w⁻¹ * v)
  rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul] at h
  rw [h]
  rfl

omit [Fintype K] in
/-- If `a` generates `F` over `K`, a linear map that vanishes on `1, a, …, a^(d-1)`,
`d = [F : K]`, is zero. -/
theorem eq_zero_of_pow {a : F} (hgen : IntermediateField.adjoin K {a} = ⊤) (μ : F →ₗ[K] K)
    (hμ : ∀ r, r < Module.finrank K F → μ (a ^ r) = 0) : μ = 0 := by
  have : Module.Finite K F := Module.Finite.of_finite
  have hdeg : (minpoly K a).natDegree = Module.finrank K F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq K a).mp hgen
  have hli := linearIndependent_pow (K := K) a
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hdeg])
  apply LinearMap.ext_on hspan
  rintro _ ⟨i, rfl⟩
  have h := hμ i (by rw [← hdeg]; exact i.isLt)
  rw [LinearMap.zero_apply]
  exact h

/-- A generator of the multiplicative group: it has order `|F| - 1` and generates `F`. -/
theorem exists_generator (K : Type*) (F : Type*) [Field K] [Field F] [Fintype F]
    [Algebra K F] :
    ∃ a : F, a ≠ 0 ∧ orderOf a = Fintype.card F - 1 ∧ IntermediateField.adjoin K {a} = ⊤ := by
  classical
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨(α : F), α.ne_zero, ?_, ?_⟩
  · rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card,
      Fintype.card_units]
  · rw [eq_top_iff]
    rintro x -
    by_cases hx : x = 0
    · rw [hx]
      exact (IntermediateField.adjoin K {(α : F)}).zero_mem
    · obtain ⟨n, hn⟩ := Set.mem_range.mp (hα (Units.mk0 x hx))
      have hxn : x = (α : F) ^ n := by
        have h := congrArg (fun u : Fˣ => (u : F)) hn
        simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h
        exact h.symm
      rw [hxn]
      exact zpow_mem (IntermediateField.mem_adjoin_simple_self K (α : F)) n

/-- Lemma 1 for given fields `K ⊆ F` with `q` and `q^d` elements. -/
theorem lemma1_field {q d p : ℕ} (hK : Fintype.card K = q) (hF : Fintype.card F = q ^ d)
    {rows : List (List ℤ)} (h : IsOLH q p rows) :
    ∃ rows', IsOLH (q ^ d) ((q ^ d - 1) / (q - 1) / d * p) rows' := by
  classical
  have : Module.Finite K F := Module.Finite.of_finite
  have hq2 : 2 ≤ q := by
    rw [← hK]
    exact Fintype.one_lt_card
  have hfr : Module.finrank K F = d := by
    have e := Module.card_eq_pow_finrank (K := K) (V := F)
    rw [hK, hF] at e
    exact (Nat.pow_right_injective hq2 e).symm
  obtain ⟨a, ha0, hord, hgen⟩ := exists_generator K F
  rw [hF] at hord
  obtain ⟨lam, hlam⟩ : ∃ lam : F →ₗ[K] K, lam ≠ 0 := by
    obtain ⟨φ, hφ, -⟩ := (⊥ : Submodule K F).exists_le_ker_of_lt_top bot_lt_top
    exact ⟨φ, hφ⟩
  have htd : (q ^ d - 1) / (q - 1) / d * d * (q - 1) ≤ q ^ d - 1 :=
    calc (q ^ d - 1) / (q - 1) / d * d * (q - 1)
        ≤ (q ^ d - 1) / (q - 1) * (q - 1) :=
          Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ q ^ d - 1 := Nat.div_mul_le_self _ _
  let κ : K ≃ Fin q := Fintype.equivFinOfCardEq hK
  let L : ℕ → F →ₗ[K] K := fun e => lam.comp (LinearMap.mulLeft K (a ^ e))
  have hL : ∀ e x, L e x = lam (a ^ e * x) := fun e x => rfl
  have sumK : ∀ f : ℕ → ℤ, ∑ u : K, f (κ u) = ∑ u ∈ range q, f u := by
    intro f
    rw [Equiv.sum_comp κ (fun i : Fin q => f i), Fin.sum_univ_eq_sum_range]
  refine array_isOLH (X := F) (fun e x => ((κ (L e x) : Fin q) : ℕ)) hF ?_ ?_ ?_ ?_ h
  · intro e _ x
    exact (κ (L e x)).isLt
  · -- two different columns
    intro e e' he he' hne f g hf
    have hsurj : Function.Surjective ((L e).prod (L e')) := by
      rw [← LinearMap.range_eq_top]
      by_contra hrange
      obtain ⟨φ, hφ0, hle⟩ := (LinearMap.range ((L e).prod (L e'))).exists_le_ker_of_lt_top
        (lt_top_iff_ne_top.mpr hrange)
      have hφ : ∀ x, φ (L e x, L e' x) = 0 := fun x =>
        LinearMap.mem_ker.mp (hle (LinearMap.mem_range.mpr ⟨x, rfl⟩))
      have hφuv : ∀ u v : K, φ (u, v) = u * φ (1, 0) + v * φ (0, 1) := by
        intro u v
        have e1 : ((u, v) : K × K) = u • ((1, 0) : K × K) + v • ((0, 1) : K × K) := by simp
        rw [e1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hne0 : ¬ (φ (1, 0) = 0 ∧ φ (0, 1) = 0) := by
        rintro ⟨z1, z2⟩
        apply hφ0
        apply LinearMap.ext
        rintro ⟨u, v⟩
        rw [hφuv, z1, z2]
        simp
      have hw : φ (1, 0) • a ^ e + φ (0, 1) • a ^ e' = 0 := by
        apply eq_zero_of_forall_mul hlam
        intro x
        have h0 := hφ x
        rw [hφuv, hL, hL] at h0
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul]
        linear_combination h0
      have hc1 : φ (1, 0) ≠ 0 := by
        intro z1
        rw [z1, zero_smul, zero_add] at hw
        rcases smul_eq_zero.mp hw with z2 | z2
        · exact hne0 ⟨z1, z2⟩
        · exact pow_ne_zero _ ha0 z2
      have hc2 : φ (0, 1) ≠ 0 := by
        intro z2
        rw [z2, zero_smul, add_zero] at hw
        rcases smul_eq_zero.mp hw with z1 | z1
        · exact hne0 ⟨z1, z2⟩
        · exact pow_ne_zero _ ha0 z1
      -- `a^e` is a multiple of `a^e'` by an element of `K`
      have hk : a ^ e = (-(φ (1, 0))⁻¹ * φ (0, 1)) • a ^ e' := by
        have e1 : φ (1, 0) • a ^ e = -(φ (0, 1) • a ^ e') := eq_neg_of_add_eq_zero_left hw
        calc a ^ e = (φ (1, 0))⁻¹ • (φ (1, 0) • a ^ e) := by
              rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
          _ = (-(φ (1, 0))⁻¹ * φ (0, 1)) • a ^ e' := by
              rw [e1, smul_neg, smul_smul, neg_mul, neg_smul]
      have hk0 : -(φ (1, 0))⁻¹ * φ (0, 1) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc1)) hc2
      have hpow : a ^ (e * (q - 1)) = a ^ (e' * (q - 1)) := by
        rw [pow_mul, pow_mul, hk, smul_pow]
        have e1 : (-(φ (1, 0))⁻¹ * φ (0, 1)) ^ (q - 1) = 1 := by
          rw [← hK]
          exact FiniteField.pow_card_sub_one_eq_one _ hk0
        rw [e1, one_smul]
      have hq1 : 0 < q - 1 := by omega
      have b1 : e * (q - 1) < orderOf a := by
        rw [hord]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right he hq1) htd
      have b2 : e' * (q - 1) < orderOf a := by
        rw [hord]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right he' hq1) htd
      exact hne (Nat.eq_of_mul_eq_mul_right hq1 (pow_injOn_Iio_orderOf b1 b2 hpow))
    have hs := sum_comp_surj ((L e).prod (L e')).toAddMonoidHom hsurj
      (fun y : K × K => f (κ y.1) * g (κ y.2)) (by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum]
        rw [← Finset.sum_mul, sumK f, hf, zero_mul])
    exact hs
  · -- one column
    intro e _ f hf
    have hsurj : Function.Surjective (L e) := by
      obtain ⟨v, hv⟩ : ∃ v, lam v ≠ 0 := by
        by_contra hcon
        apply hlam
        apply LinearMap.ext
        intro v
        by_contra hv
        exact hcon ⟨v, hv⟩
      intro u
      refine ⟨(a ^ e)⁻¹ * ((u / lam v) • v), ?_⟩
      rw [hL, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha0), one_mul, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hv]
    have hs := sum_comp_surj (L e).toAddMonoidHom hsurj (fun y : K => f (κ y)) (by
      rw [sumK f, hf])
    exact hs
  · -- `d` consecutive columns separate the elements of `F`
    intro m _ x y hxy
    have hz : a ^ (d * m) * (x - y) = 0 := by
      apply eq_zero_of_forall_mul hlam
      intro w
      have hμ : lam.comp (LinearMap.mulRight K (a ^ (d * m) * (x - y))) = 0 := by
        apply eq_zero_of_pow hgen
        intro r hr
        rw [hfr] at hr
        have e1 := hxy r hr
        have e2 : L (d * m + r) x = L (d * m + r) y := κ.injective (Fin.ext e1)
        rw [hL, hL] at e2
        show lam (a ^ r * (a ^ (d * m) * (x - y))) = 0
        have e3 : a ^ r * (a ^ (d * m) * (x - y)) =
            a ^ (d * m + r) * x - a ^ (d * m + r) * y := by
          rw [pow_add]
          ring
        rw [e3, map_sub, e2, sub_self]
      have h0 := LinearMap.congr_fun hμ w
      have h1 : lam (w * (a ^ (d * m) * (x - y))) = 0 := h0
      rw [mul_comm]
      exact h1
    rcases mul_eq_zero.mp hz with z | z
    · exact absurd z (pow_ne_zero _ ha0)
    · exact sub_eq_zero.mp z

end field

/-! ## Lemma 1 -/

/-- **Lemma 1.**  For a prime power `q` and `d ≥ 1`, an orthogonal Latin hypercube with `q`
runs and `p` columns gives one with `q^d` runs and `⌊N/d⌋ · p` columns,
`N = (q^d - 1)/(q - 1)`. -/
theorem lemma1 {q : ℕ} (hq : IsPrimePow q) {d : ℕ} (hd : 1 ≤ d) {p : ℕ}
    {rows : List (List ℤ)} (h : IsOLH q p rows) :
    ∃ rows', IsOLH (q ^ d) ((q ^ d - 1) / (q - 1) / d * p) rows' := by
  obtain ⟨p', n, hp', hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p'.Prime := ⟨hp'⟩
  have : NeZero d := ⟨by omega⟩
  let : Fintype (GaloisField p' n) := Fintype.ofFinite _
  let : Fintype (FiniteField.Extension (GaloisField p' n) p' d) := Fintype.ofFinite _
  have hK : Fintype.card (GaloisField p' n) = p' ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p' n (by omega)
  have hF : Fintype.card (FiniteField.Extension (GaloisField p' n) p' d) = (p' ^ n) ^ d := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card, hK]
  exact lemma1_field hK hF h

end OLHLemma1
