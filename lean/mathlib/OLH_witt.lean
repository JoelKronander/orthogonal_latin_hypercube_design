import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import OLH_symbol

/-!
# The Hasse invariant does not depend on the orthogonal basis

`V` is a vector space over a field `F` of characteristic zero with a symmetric bilinear
form `B`, and `h` is a symbol on `F` (`OLH_symbol.lean`).  An *orthogonal family* is a list of
vectors that are mutually orthogonal and have non-zero lengths `B x x`.

Main statements:

* `exchange`: if `v` lies in the span of an orthogonal family `e` and `B v v ≠ 0`, then there
  is an orthogonal family that starts with `v`, has the same span and the same number of
  vectors as `e`, the same Hasse invariant, and the same product of lengths up to a square.
* `complete`: an orthogonal family `g` inside the span of an orthogonal family `e` can be
  completed by a list `r` to an orthogonal family `g ++ r` with the same span, the same number
  of vectors, the same Hasse invariant and the same product of lengths up to a square.

`complete` with `g` a second orthogonal basis is the statement that the Hasse invariant and
the discriminant of a quadratic space do not depend on the orthogonal basis (Serre, *A Course
in Arithmetic*, Chapter IV, Theorem 5 and Section 1.2).  The proof is Witt's: one vector is
exchanged at a time, and each exchange changes two lengths at once (`IsSymbol.binary`).

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

set_option linter.unusedSectionVars false

namespace OLHHasse

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A symmetric bilinear form, given as a function of two vectors. -/
structure IsSymBil (B : V → V → F) : Prop where
  symm : ∀ x y, B x y = B y x
  add_left : ∀ x y z, B (x + y) z = B x z + B y z
  smul_left : ∀ (c : F) x y, B (c • x) y = c * B x y

namespace IsSymBil

variable {B : V → V → F}

theorem add_right (hB : IsSymBil B) (x y z : V) : B x (y + z) = B x y + B x z := by
  rw [hB.symm x (y + z), hB.add_left, hB.symm y x, hB.symm z x]

theorem smul_right (hB : IsSymBil B) (c : F) (x y : V) : B x (c • y) = c * B x y := by
  rw [hB.symm x (c • y), hB.smul_left, hB.symm y x]

theorem zero_left (hB : IsSymBil B) (y : V) : B 0 y = 0 := by
  have h0 := hB.smul_left 0 (0 : V) y
  rwa [zero_smul, zero_mul] at h0

theorem zero_right (hB : IsSymBil B) (x : V) : B x 0 = 0 := by
  rw [hB.symm x 0]
  exact hB.zero_left x

end IsSymBil

/-! ## Spans of lists -/

variable (F) in
/-- The span of the vectors of a list. -/
def lspan (e : List V) : Submodule F V := Submodule.span F {x | x ∈ e}

theorem mem_lspan_of_mem {e : List V} {x : V} (hx : x ∈ e) : x ∈ lspan F e :=
  Submodule.subset_span hx

theorem lspan_nil : lspan F ([] : List V) = ⊥ := by
  unfold lspan
  have h0 : {x : V | x ∈ ([] : List V)} = ∅ := by
    ext x; simp
  rw [h0, Submodule.span_empty]

theorem mem_lspan_cons {x v : V} {e : List V} :
    v ∈ lspan F (x :: e) ↔ ∃ c : F, ∃ z ∈ lspan F e, v = c • x + z := by
  unfold lspan
  have h0 : {y : V | y ∈ x :: e} = insert x {y | y ∈ e} := by
    ext y; simp
  rw [h0, Submodule.mem_span_insert]

theorem lspan_perm {e e' : List V} (p : e.Perm e') : lspan F e = lspan F e' := by
  unfold lspan
  have h0 : {x : V | x ∈ e} = {x | x ∈ e'} := by
    ext y
    exact p.mem_iff
  rw [h0]

theorem lspan_le {e : List V} {K : Submodule F V} (hK : ∀ x ∈ e, x ∈ K) : lspan F e ≤ K :=
  Submodule.span_le.mpr hK

theorem lspan_cons_congr {x : V} {e e' : List V} (he : lspan F e = lspan F e') :
    lspan F (x :: e) = lspan F (x :: e') := by
  ext v
  rw [mem_lspan_cons, mem_lspan_cons, he]

theorem lspan_pair_congr {v w y z : V} {l : List V}
    (hv : v ∈ lspan F (y :: z :: l)) (hw : w ∈ lspan F (y :: z :: l))
    (hy : y ∈ lspan F (v :: w :: l)) (hz : z ∈ lspan F (v :: w :: l)) :
    lspan F (v :: w :: l) = lspan F (y :: z :: l) := by
  apply le_antisymm
  · apply lspan_le
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hw
    · exact mem_lspan_of_mem (by simp [hx])
  · apply lspan_le
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hz
    · exact mem_lspan_of_mem (by simp [hx])

theorem perm_cons_of_mem {α : Type*} {y : α} {e : List α} (hy : y ∈ e) :
    ∃ e' : List α, e.Perm (y :: e') := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
  exact ⟨s ++ t, List.perm_middle⟩

/-! ## Orthogonal families -/

variable {B : V → V → F}

/-- The vectors orthogonal to `x`. -/
def orthoSub (hB : IsSymBil B) (x : V) : Submodule F V where
  carrier := {z | B x z = 0}
  add_mem' := by
    intro a b ha hb
    change B x a = 0 at ha; change B x b = 0 at hb; change B x (a + b) = 0
    rw [hB.add_right, ha, hb, add_zero]
  zero_mem' := hB.zero_right x
  smul_mem' := by
    intro c a ha
    change B x a = 0 at ha; change B x (c • a) = 0
    rw [hB.smul_right, ha, mul_zero]

/-- A vector orthogonal to every vector of a list is orthogonal to its span. -/
theorem orth_lspan (hB : IsSymBil B) {x : V} {e : List V} (hx : ∀ y ∈ e, B x y = 0) {z : V}
    (hz : z ∈ lspan F e) : B x z = 0 := by
  have hle : lspan F e ≤ orthoSub hB x := lspan_le hx
  exact hle hz

/-- An orthogonal family: mutually orthogonal vectors of non-zero length. -/
def Ortho (B : V → V → F) (e : List V) : Prop :=
  e.Pairwise (fun x y => B x y = 0) ∧ ∀ x ∈ e, B x x ≠ 0

/-- The lengths of the vectors of a list. -/
def lens (B : V → V → F) (e : List V) : List F := e.map (fun x => B x x)

theorem lens_cons (x : V) (e : List V) : lens B (x :: e) = B x x :: lens B e := rfl

theorem lens_nz {e : List V} (he : Ortho B e) : ∀ a ∈ lens B e, a ≠ 0 := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact he.2 x hx

theorem lens_perm {e e' : List V} (p : e.Perm e') : (lens B e).Perm (lens B e') :=
  p.map _

theorem Ortho.perm (hB : IsSymBil B) {e e' : List V} (p : e.Perm e') (he : Ortho B e) :
    Ortho B e' := by
  refine ⟨(p.pairwise_iff ?_).mp he.1, fun x hx => he.2 x (p.mem_iff.mpr hx)⟩
  intro x y hxy
  rw [hB.symm y x]
  exact hxy

theorem Ortho.tail {x : V} {e : List V} (he : Ortho B (x :: e)) : Ortho B e :=
  ⟨(List.pairwise_cons.mp he.1).2, fun y hy => he.2 y (by simp [hy])⟩

theorem Ortho.head {x : V} {e : List V} (he : Ortho B (x :: e)) : ∀ y ∈ e, B x y = 0 :=
  (List.pairwise_cons.mp he.1).1

theorem Ortho.cons {x : V} {e : List V} (hx : ∀ y ∈ e, B x y = 0) (hxx : B x x ≠ 0)
    (he : Ortho B e) : Ortho B (x :: e) := by
  refine ⟨List.pairwise_cons.mpr ⟨hx, he.1⟩, ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hxx
  · exact he.2 y hy

/-- The length of a vector of the span of an orthogonal family, from its products with the
family. -/
theorem parseval (hB : IsSymBil B) : ∀ (e : List V), Ortho B e → ∀ v ∈ lspan F e,
    B v v = (e.map (fun y => B v y ^ 2 / B y y)).sum
  | [], _, v, hv => by
      rw [lspan_nil, Submodule.mem_bot] at hv
      subst hv
      simp [hB.zero_left]
  | x :: e, he, v, hv => by
      obtain ⟨c, z, hz, rfl⟩ := mem_lspan_cons.mp hv
      have hxe : ∀ y ∈ e, B x y = 0 := he.head
      have hx : B x x ≠ 0 := he.2 x (by simp)
      have hxz : B x z = 0 := orth_lspan hB hxe hz
      have hzx : B z x = 0 := by rw [hB.symm z x]; exact hxz
      have ih := parseval hB e he.tail z hz
      have h1 : B (c • x + z) x = c * B x x := by
        rw [hB.add_left, hB.smul_left, hzx, add_zero]
      have h2 : ∀ y ∈ e, B (c • x + z) y ^ 2 / B y y = B z y ^ 2 / B y y := by
        intro y hy
        rw [hB.add_left, hB.smul_left, hxe y hy, mul_zero, zero_add]
      have h3 : B (c • x + z) (c • x + z) = c * c * B x x + B z z := by
        simp only [hB.add_left, hB.add_right, hB.smul_left, hB.smul_right, hxz, hzx]
        ring
      have h4 : (c * B x x) ^ 2 / B x x = c * c * B x x := by
        rw [div_eq_iff hx]; ring
      rw [List.map_cons, List.sum_cons, List.map_congr_left h2, ← ih, h1, h3, h4]

/-- In an orthogonal family of at least two vectors, some vector `y` can be split off from a
given vector `v` of non-zero length so that the rest of `v` has non-zero length. -/
theorem exists_split (hB : IsSymBil B) [CharZero F] {e : List V} (he : Ortho B e)
    (hlen : 2 ≤ e.length) {v : V} (hv : v ∈ lspan F e) (hq : B v v ≠ 0) :
    ∃ y ∈ e, B v y ^ 2 / B y y ≠ B v v := by
  by_contra hcon
  push Not at hcon
  have hp := parseval hB e he v hv
  rw [List.map_congr_left hcon, List.map_const', List.sum_replicate, nsmul_eq_mul] at hp
  have h0 : ((e.length : F) - 1) * B v v = 0 := by linear_combination -hp
  rcases mul_eq_zero.mp h0 with h1 | h1
  · have h2 : (e.length : F) = ((1 : ℕ) : F) := by
      rw [Nat.cast_one]; linear_combination h1
    have h3 : e.length = 1 := Nat.cast_injective h2
    omega
  · exact hq h1

/-! ## The binary step -/

/-- **The binary step.** In an orthogonal family that starts with `y, z`, the pair `y, z` can
be replaced by `c y + z` and a second vector, without changing the span, the Hasse invariant,
or the product of the lengths up to a square. -/
theorem binary_step {h : F → F → ℤ} (hs : IsSymbol h) (hB : IsSymBil B) {y z : V}
    {l : List V} (ho : Ortho B (y :: z :: l)) (c : F)
    (hq : B (c • y + z) (c • y + z) ≠ 0) :
    ∃ w : V, Ortho B ((c • y + z) :: w :: l) ∧
      lspan F ((c • y + z) :: w :: l) = lspan F (y :: z :: l) ∧
      hasse h (lens B ((c • y + z) :: w :: l)) = hasse h (lens B (y :: z :: l)) ∧
      (lens B ((c • y + z) :: w :: l)).prod = (lens B (y :: z :: l)).prod *
        (B (c • y + z) (c • y + z) * B (c • y + z) (c • y + z)) := by
  have hyl : ∀ u ∈ z :: l, B y u = 0 := ho.head
  have hzl : ∀ u ∈ l, B z u = 0 := ho.tail.head
  have hyz : B y z = 0 := hyl z (by simp)
  have hzy : B z y = 0 := by rw [hB.symm z y]; exact hyz
  have ha : B y y ≠ 0 := ho.2 y (by simp)
  have hb : B z z ≠ 0 := ho.2 z (by simp)
  have hol : Ortho B l := ho.tail.tail
  have hP : (lens B l).prod ≠ 0 := prod_ne_zero' (lens_nz hol)
  -- the lengths
  have hqv : B (c • y + z) (c • y + z) = c * c * B y y + B z z := by
    simp only [hB.add_left, hB.add_right, hB.smul_left, hB.smul_right, hyz, hzy]
    ring
  set a := B y y with ha_def
  set b := B z z with hb_def
  set q := B (c • y + z) (c • y + z) with hq_def
  -- the second vector
  refine ⟨b • y + (-(c * a)) • z, ?_, ?_, ?_, ?_⟩
  all_goals
    have hvw : B (c • y + z) (b • y + (-(c * a)) • z) = 0 := by
      simp only [hB.add_left, hB.add_right, hB.smul_left, hB.smul_right, hyz, hzy,
        ← ha_def, ← hb_def]
      ring
    have hww : B (b • y + (-(c * a)) • z) (b • y + (-(c * a)) • z) = a * b * q := by
      rw [hqv]
      simp only [hB.add_left, hB.add_right, hB.smul_left, hB.smul_right, hyz, hzy,
        ← ha_def, ← hb_def]
      ring
    have hww0 : B (b • y + (-(c * a)) • z) (b • y + (-(c * a)) • z) ≠ 0 := by
      rw [hww]; exact mul_ne_zero (mul_ne_zero ha hb) hq
  · -- orthogonal family
    have hvl : ∀ u ∈ l, B (c • y + z) u = 0 := by
      intro u hu
      rw [hB.add_left, hB.smul_left, hyl u (by simp [hu]), hzl u hu, mul_zero, add_zero]
    have hwl : ∀ u ∈ l, B (b • y + (-(c * a)) • z) u = 0 := by
      intro u hu
      rw [hB.add_left, hB.smul_left, hB.smul_left, hyl u (by simp [hu]), hzl u hu, mul_zero,
        mul_zero, add_zero]
    apply Ortho.cons _ hq (Ortho.cons hwl hww0 hol)
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hvw
    · exact hvl u hu
  · -- same span
    have hy0 : y ∈ lspan F (y :: z :: l) := mem_lspan_of_mem (by simp)
    have hz0 : z ∈ lspan F (y :: z :: l) := mem_lspan_of_mem (by simp)
    have hv1 : (c • y + z) ∈ lspan F ((c • y + z) :: (b • y + (-(c * a)) • z) :: l) :=
      mem_lspan_of_mem (by simp)
    have hw1 : (b • y + (-(c * a)) • z) ∈
        lspan F ((c • y + z) :: (b • y + (-(c * a)) • z) :: l) :=
      mem_lspan_of_mem (by simp)
    have hy1 : y ∈ lspan F ((c • y + z) :: (b • y + (-(c * a)) • z) :: l) := by
      have e1 : q • y = (c * a) • (c • y + z) + (b • y + (-(c * a)) • z) := by
        rw [hqv]; module
      have hmem : q⁻¹ • ((c * a) • (c • y + z) + (b • y + (-(c * a)) • z)) ∈
          lspan F ((c • y + z) :: (b • y + (-(c * a)) • z) :: l) :=
        Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) hw1)
      have e2 : q⁻¹ • ((c * a) • (c • y + z) + (b • y + (-(c * a)) • z)) = y := by
        rw [← e1, smul_smul, inv_mul_cancel₀ hq, one_smul]
      rw [e2] at hmem
      exact hmem
    have hz1 : z ∈ lspan F ((c • y + z) :: (b • y + (-(c * a)) • z) :: l) := by
      have hmem : (c • y + z) + (-c) • y ∈
          lspan F ((c • y + z) :: (b • y + (-(c * a)) • z) :: l) :=
        Submodule.add_mem _ hv1 (Submodule.smul_mem _ _ hy1)
      have e3 : (c • y + z) + (-c) • y = z := by module
      rw [e3] at hmem
      exact hmem
    exact lspan_pair_congr (Submodule.add_mem _ (Submodule.smul_mem _ _ hy0) hz0)
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hy0) (Submodule.smul_mem _ _ hz0)) hy1 hz1
  · -- same Hasse invariant
    have hd0 : a * b * q ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hq
    have hbin : h a b = h q (a * b * q) :=
      hs.binary (x := c) (y := 1) (t := q) ha hb hq hd0 (hqv.trans (by ring)) (by ring)
    simp only [lens_cons, hasse, List.prod_cons, hww]
    rw [hs.mul_right q (a * b * q) _ hq hd0 hP, hs.mul_right a b _ ha hb hP, ← hbin]
    have e4 : h q (lens B l).prod * h (a * b * q) (lens B l).prod
        = h a (lens B l).prod * h b (lens B l).prod := by
      rw [← hs.mul_left hq hd0 hP, ← hs.mul_left ha hb hP]
      have e5 : q * (a * b * q) = a * b * (q * q) := by ring
      rw [e5, hs.mul_sq_left (mul_ne_zero ha hb) hP hq]
    linear_combination (h a b * hasse h (lens B l)) * e4
  · -- the product of the lengths
    simp only [lens_cons, List.prod_cons, hww]
    ring

/-! ## The exchange step -/

/-- **Exchange.** A vector `v` of non-zero length in the span of an orthogonal family `e` is
the first vector of an orthogonal family with the same span, the same number of vectors, the
same Hasse invariant and the same product of lengths up to a square. -/
theorem exchange {h : F → F → ℤ} (hs : IsSymbol h) (hB : IsSymBil B) [CharZero F] :
    ∀ (n : ℕ) (e : List V), e.length = n → Ortho B e → ∀ v ∈ lspan F e, B v v ≠ 0 →
      ∃ e' : List V, Ortho B (v :: e') ∧ lspan F (v :: e') = lspan F e ∧
        (v :: e').length = n ∧ hasse h (lens B (v :: e')) = hasse h (lens B e) ∧
        ∃ s : F, s ≠ 0 ∧ (lens B (v :: e')).prod = (lens B e).prod * (s * s) := by
  intro n
  induction n with
  | zero =>
      intro e hlen _ v hv hq
      rw [List.length_eq_zero_iff.mp hlen, lspan_nil, Submodule.mem_bot] at hv
      exact absurd (by rw [hv]; exact hB.zero_left 0) hq
  | succ n ih =>
      intro e hlen he v hv hq
      by_cases hn : n = 0
      · -- one vector
        subst hn
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
        obtain ⟨c, z, hz, rfl⟩ := mem_lspan_cons.mp hv
        rw [lspan_nil, Submodule.mem_bot] at hz
        subst hz
        have hx : B x x ≠ 0 := he.2 x (by simp)
        have hvv : B (c • x + 0) (c • x + 0) = B x x * (c * c) := by
          rw [add_zero, hB.smul_left, hB.smul_right]; ring
        have hc : c ≠ 0 := by
          rintro rfl
          apply hq
          rw [hvv]; ring
        refine ⟨[], ?_, ?_, rfl, ?_, c, hc, ?_⟩
        · exact Ortho.cons (by simp) hq ⟨List.Pairwise.nil, by simp⟩
        · apply le_antisymm
          · apply lspan_le
            intro u hu
            rw [List.mem_singleton.mp hu]
            exact hv
          · apply lspan_le
            intro u hu
            rw [List.mem_singleton.mp hu]
            have hmem : c⁻¹ • (c • x + 0) ∈ lspan F [c • x + 0] :=
              Submodule.smul_mem _ _ (mem_lspan_of_mem (by simp))
            have e1 : c⁻¹ • (c • x + 0) = x := by
              rw [add_zero, smul_smul, inv_mul_cancel₀ hc, one_smul]
            rw [e1] at hmem
            exact hmem
        · simp only [lens, List.map_cons, List.map_nil, hasse, List.prod_nil]
          rw [hs.right_one hq, hs.right_one hx]
        · simp only [lens, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          exact hvv
      · -- at least two vectors: split off a vector `y`
        have hlen2 : 2 ≤ e.length := by omega
        obtain ⟨y, hye, hty⟩ := exists_split hB he hlen2 hv hq
        obtain ⟨e₁, hperm⟩ := perm_cons_of_mem hye
        have he₁ : Ortho B (y :: e₁) := he.perm hB hperm
        have hlen₁ : e₁.length = n := by
          have := hperm.length_eq
          simp only [List.length_cons] at this
          omega
        have hv₁ : v ∈ lspan F (y :: e₁) := by rw [← lspan_perm hperm]; exact hv
        obtain ⟨c, z, hz, rfl⟩ := mem_lspan_cons.mp hv₁
        have hy : B y y ≠ 0 := he₁.2 y (by simp)
        have hyz : B y z = 0 := orth_lspan hB he₁.head hz
        have hzy : B z y = 0 := by rw [hB.symm z y]; exact hyz
        have hqv : B (c • y + z) (c • y + z) = c * c * B y y + B z z := by
          simp only [hB.add_left, hB.add_right, hB.smul_left, hB.smul_right, hyz, hzy]
          ring
        have hvy : B (c • y + z) y = c * B y y := by
          rw [hB.add_left, hB.smul_left, hzy, add_zero]
        have hzz : B z z ≠ 0 := by
          intro h0
          apply hty
          rw [hvy, hqv, h0, add_zero, div_eq_iff hy]
          ring
        -- the induction hypothesis for `z` in the span of the other vectors
        obtain ⟨e₂, ho₂, hsp₂, _, hh₂, s₂, hs₂, hp₂⟩ := ih e₁ hlen₁ he₁.tail z hz hzz
        have hyl : ∀ u ∈ z :: e₂, B y u = 0 := by
          intro u hu
          apply orth_lspan hB he₁.head
          rw [← hsp₂]
          exact mem_lspan_of_mem hu
        have ho₃ : Ortho B (y :: z :: e₂) := Ortho.cons hyl hy ho₂
        have hP₁ : (lens B e₁).prod ≠ 0 := prod_ne_zero' (lens_nz he₁.tail)
        obtain ⟨w, how, hspw, hhw, hpw⟩ := binary_step hs hB ho₃ c hq
        refine ⟨w :: e₂, how, ?_, ?_, ?_, s₂ * B (c • y + z) (c • y + z),
          mul_ne_zero hs₂ hq, ?_⟩
        · rw [hspw, lspan_cons_congr hsp₂, ← lspan_perm hperm]
        · have := hperm.length_eq
          have h2 := congrArg List.length (rfl : z :: e₂ = z :: e₂)
          simp only [List.length_cons] at *
          omega
        · rw [hhw, lens_cons, hasse_cons_congr hs hy hP₁ hs₂ hp₂ hh₂, ← lens_cons]
          exact (hasse_perm hs (lens_perm hperm) (lens_nz he)).symm
        · rw [hpw, lens_cons, List.prod_cons, hp₂, (lens_perm hperm).prod_eq, lens_cons,
            List.prod_cons]
          ring

/-! ## Completion -/

/-- **Completion.** An orthogonal family `g` in the span of an orthogonal family `e` is
completed by a list `r` to an orthogonal family with the same span, the same number of
vectors, the same Hasse invariant and the same product of lengths up to a square. -/
theorem complete {h : F → F → ℤ} (hs : IsSymbol h) (hB : IsSymBil B) [CharZero F] :
    ∀ (g e : List V), Ortho B e → Ortho B g → (∀ x ∈ g, x ∈ lspan F e) →
      ∃ r : List V, Ortho B (g ++ r) ∧ lspan F (g ++ r) = lspan F e ∧
        (g ++ r).length = e.length ∧ hasse h (lens B (g ++ r)) = hasse h (lens B e) ∧
        ∃ s : F, s ≠ 0 ∧ (lens B (g ++ r)).prod = (lens B e).prod * (s * s)
  | [], e, he, _, _ =>
      ⟨e, he, rfl, rfl, rfl, 1, one_ne_zero, by rw [List.nil_append]; ring⟩
  | x :: g, e, he, hg, hsub => by
      have hx : B x x ≠ 0 := hg.2 x (by simp)
      obtain ⟨e₁, ho₁, hsp₁, hlen₁, hh₁, s₁, hs₁, hp₁⟩ :=
        exchange hs hB e.length e rfl he x (hsub x (by simp)) hx
      have hxe₁ : ∀ u ∈ e₁, B x u = 0 := ho₁.head
      have hsub' : ∀ u ∈ g, u ∈ lspan F e₁ := by
        intro u hu
        have hu' : u ∈ lspan F (x :: e₁) := by
          rw [hsp₁]; exact hsub u (by simp [hu])
        obtain ⟨c, z, hz, rfl⟩ := mem_lspan_cons.mp hu'
        have hxu : B x (c • x + z) = 0 := hg.head _ hu
        have hxz : B x z = 0 := orth_lspan hB hxe₁ hz
        rw [hB.add_right, hB.smul_right, hxz, add_zero] at hxu
        have hc : c = 0 := by
          rcases mul_eq_zero.mp hxu with h0 | h0
          · exact h0
          · exact absurd h0 hx
        rw [hc, zero_smul, zero_add]
        exact hz
      obtain ⟨r, hor, hspr, hlenr, hhr, s₂, hs₂, hp₂⟩ :=
        complete hs hB g e₁ ho₁.tail hg.tail hsub'
      have hP₁ : (lens B e₁).prod ≠ 0 := prod_ne_zero' (lens_nz ho₁.tail)
      refine ⟨r, ?_, ?_, ?_, ?_, s₁ * s₂, mul_ne_zero hs₁ hs₂, ?_⟩
      · apply Ortho.cons _ hx hor
        intro u hu
        apply orth_lspan hB hxe₁
        rw [← hspr]
        exact mem_lspan_of_mem hu
      · rw [List.cons_append, lspan_cons_congr hspr, hsp₁]
      · simp only [List.cons_append, List.length_cons] at hlen₁ ⊢
        omega
      · rw [List.cons_append, lens_cons, hasse_cons_congr hs hx hP₁ hs₂ hp₂ hhr, ← lens_cons,
          hh₁]
      · have hp₁' : B x x * (lens B e₁).prod = (lens B e).prod * (s₁ * s₁) := by
          rw [← hp₁, lens_cons, List.prod_cons]
        rw [List.cons_append, lens_cons, List.prod_cons, hp₂]
        linear_combination (s₂ * s₂) * hp₁'

end OLHHasse
