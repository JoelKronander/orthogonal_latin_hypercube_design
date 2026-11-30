import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import OLH_witt

/-!
# Theorem 2 for a general symbol

`theorem2_abstract`: in a space with an orthogonal basis of unit lengths, let `u` and the
vectors of the list `cs` be mutually orthogonal, with lengths `N` and `S`.  With

`RR h N S k = h S (-1) ^ (k (k - 1) / 2) * h (S ^ k) (-N) * h N (-1)`

(the quantity `R_p` of the paper) and `k` the number of vectors of `cs`:

* if `k + 1` is the dimension, then `N * S ^ k` is a square and `RR = 1`;
* if `k + 2` is the dimension, then `RR = 1`;
* if `k + 3` is the dimension and `-(N * S ^ k)` is a square, then `RR = 1`.

`theorem2_vectors` is the same statement for the space `F^n` with the sum of products.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

set_option linter.unusedSectionVars false

namespace OLHHasse

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {B : V → V → F} {h : F → F → ℤ}

/-- The quantity `R_p` of the paper for a symbol `h`: `N` is the length of the all-ones
vector, `S` the length of a column, `k` the number of columns. -/
def RR (h : F → F → ℤ) (N S : F) (k : ℕ) : ℤ :=
  h S (-1) ^ (k * (k - 1) / 2) * h (S ^ k) (-N) * h N (-1)

/-- `R` is the Hasse invariant of the lengths `N, S, …, S` times `h δ (-1)`, `δ = N S^k`. -/
theorem hasse_U (hs : IsSymbol h) {N S : F} (hN : N ≠ 0) (hS : S ≠ 0) (k : ℕ) :
    hasse h (N :: List.replicate k S) * h (N * S ^ k) (-1) = RR h N S k := by
  have hm : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hSk : S ^ k ≠ 0 := pow_ne_zero k hS
  simp only [hasse, List.prod_replicate, RR]
  rw [hasse_replicate hs hS k, hs.mul_left hN hSk hm]
  have e : -N = (-1) * N := by ring
  rw [e, hs.mul_right (S ^ k) (-1) N hSk hm hN, hs.symm (S ^ k) N hSk hN]
  ring

/-- **Theorem 2 for a general symbol and a general space.** -/
theorem theorem2_abstract (hs : IsSymbol h) (hB : IsSymBil B) [CharZero F]
    {e : List V} (he : Ortho B e) (he1 : ∀ x ∈ e, B x x = 1)
    {u : V} {cs : List V} (ho : Ortho B (u :: cs)) (hsub : ∀ x ∈ u :: cs, x ∈ lspan F e)
    {N S : F} (hS : S ≠ 0) (hu : B u u = N) (hcs : ∀ c ∈ cs, B c c = S) :
    (cs.length + 1 = e.length → IsSquare (N * S ^ cs.length) ∧ RR h N S cs.length = 1) ∧
    (cs.length + 2 = e.length → RR h N S cs.length = 1) ∧
    (cs.length + 3 = e.length → IsSquare (-(N * S ^ cs.length)) →
      RR h N S cs.length = 1) := by
  have hN : N ≠ 0 := by rw [← hu]; exact ho.2 u (by simp)
  have hD0 : N * S ^ cs.length ≠ 0 := mul_ne_zero hN (pow_ne_zero _ hS)
  obtain ⟨r, hor, _, hlen, hh, s, hs0, hp⟩ := complete hs hB (u :: cs) e he ho hsub
  -- the lengths of the three families
  have hle : lens B e = List.replicate e.length 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [lens], ?_⟩
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact he1 x hx
  have hlc : lens B cs = List.replicate cs.length S := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [lens], ?_⟩
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hcs x hx
  have hlu : lens B (u :: cs) = N :: List.replicate cs.length S := by
    rw [lens_cons, hu, hlc]
  have hlapp : lens B ((u :: cs) ++ r) = (N :: List.replicate cs.length S) ++ lens B r := by
    rw [← hlu]
    simp [lens]
  have hnzU : ∀ a ∈ N :: List.replicate cs.length S, a ≠ 0 := by
    rw [← hlu]; exact lens_nz ho
  have hor_r : Ortho B r :=
    ⟨(List.pairwise_append.mp hor.1).2.1, fun x hx => hor.2 x (by simp [hx])⟩
  have hnzr : ∀ a ∈ lens B r, a ≠ 0 := lens_nz hor_r
  have hprodU : (N :: List.replicate cs.length S).prod = N * S ^ cs.length := by
    rw [List.prod_cons, List.prod_replicate]
  -- the two relations between the lengths of `r` and `N`, `S`
  have key1 : hasse h (N :: List.replicate cs.length S) * hasse h (lens B r) *
      h (N * S ^ cs.length) (lens B r).prod = 1 := by
    rw [← hprodU, ← hasse_append hs _ _ hnzU hnzr, ← hlapp, hh, hle, hasse_replicate_one hs]
  have key2 : N * S ^ cs.length * (lens B r).prod = s * s := by
    have h1 := hp
    rw [hlapp, List.prod_append, hprodU, hle, List.prod_replicate, one_pow, one_mul] at h1
    exact h1
  have hDw : h (N * S ^ cs.length) (lens B r).prod = h (N * S ^ cs.length) (-1) := by
    obtain ⟨σ, rfl⟩ : ∃ σ, σ * (N * S ^ cs.length) = s := ⟨s / _, div_mul_cancel₀ s hD0⟩
    have hσ : σ ≠ 0 := left_ne_zero_of_mul hs0
    have hw : (lens B r).prod = N * S ^ cs.length * (σ * σ) := by
      apply mul_left_cancel₀ hD0
      rw [key2]; ring
    rw [hw, hs.mul_sq_right hD0 hD0 hσ, hs.self_eq_neg_one hD0]
  have key3 : RR h N S cs.length * hasse h (lens B r) = 1 := by
    rw [← hasse_U hs hN hS, ← hDw]
    linear_combination key1
  have hfin : hasse h (lens B r) = 1 → RR h N S cs.length = 1 := by
    intro h1
    rw [h1, mul_one] at key3
    exact key3
  have hrlen : cs.length + 1 + r.length = e.length := by
    simp only [List.length_append, List.length_cons] at hlen
    exact hlen
  refine ⟨?_, ?_, ?_⟩
  · -- no vector is missing
    intro hk
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst hr
    refine ⟨⟨s, ?_⟩, hfin (by simp [lens, hasse])⟩
    simpa [lens] using key2
  · -- one vector is missing
    intro hk
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by omega : r.length = 1)
    apply hfin
    simp only [lens, List.map_cons, List.map_nil, hasse, List.prod_nil, mul_one]
    exact hs.right_one (hor_r.2 x (by simp))
  · -- two vectors are missing
    intro hk hsq
    obtain ⟨x₁, x₂, rfl⟩ := List.length_eq_two.mp (by omega : r.length = 2)
    have hw₁ : B x₁ x₁ ≠ 0 := hor_r.2 x₁ (by simp)
    have hw₂ : B x₂ x₂ ≠ 0 := hor_r.2 x₂ (by simp)
    apply hfin
    simp only [lens, List.map_cons, List.map_nil, hasse, List.prod_cons, List.prod_nil,
      mul_one] at key2 ⊢
    rw [hs.right_one hw₂, mul_one]
    obtain ⟨m, hm⟩ := hsq
    have hm0 : m ≠ 0 := by
      rintro rfl
      apply hD0
      have : -(N * S ^ cs.length) = 0 := by rw [hm]; ring
      exact neg_eq_zero.mp this
    obtain ⟨τ, rfl⟩ : ∃ τ, τ * m = s := ⟨s / m, div_mul_cancel₀ s hm0⟩
    have hτ : τ ≠ 0 := left_ne_zero_of_mul hs0
    have hneg : -B x₁ x₁ * B x₂ x₂ = τ * τ := by
      apply mul_left_cancel₀ (mul_ne_zero hm0 hm0)
      linear_combination key2 + (B x₁ x₁ * B x₂ x₂) * hm
    have h1 := hs.mul_right (B x₁ x₁) (-B x₁ x₁) (B x₂ x₂) hw₁ (neg_ne_zero.mpr hw₁) hw₂
    rw [hneg, hs.right_sq hw₁ hτ, hs.self_neg _ hw₁, one_mul] at h1
    exact h1.symm

/-- An orthogonal family in the span of an orthogonal family `e` has at most as many vectors
as `e`. -/
theorem ortho_length_le (hs : IsSymbol h) (hB : IsSymBil B) [CharZero F] {e g : List V}
    (he : Ortho B e) (hg : Ortho B g) (hsub : ∀ x ∈ g, x ∈ lspan F e) :
    g.length ≤ e.length := by
  obtain ⟨r, _, _, hlen, _⟩ := complete hs hB g e he hg hsub
  rw [List.length_append] at hlen
  omega

/-! ## The space `F^n` with the sum of products -/

/-- The sum of products of two vectors of `F^n`. -/
def dotB (n : ℕ) (x y : Fin n → F) : F := ∑ i, x i * y i

theorem dotB_isSymBil (n : ℕ) : IsSymBil (dotB (F := F) n) where
  symm := by
    intro x y
    unfold dotB
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  add_left := by
    intro x y z
    unfold dotB
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, add_mul])
  smul_left := by
    intro c x y
    unfold dotB
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc])

theorem dotB_single_left (n : ℕ) (i : Fin n) (a : F) (y : Fin n → F) :
    dotB n (Pi.single i a) y = a * y i := by
  unfold dotB
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The standard basis of `F^n`, as a list. -/
def stdB (F : Type*) [Field F] (n : ℕ) : List (Fin n → F) :=
  List.ofFn (fun i : Fin n => (Pi.single i (1 : F) : Fin n → F))

theorem mem_stdB {n : ℕ} {x : Fin n → F} (hx : x ∈ stdB F n) :
    ∃ i : Fin n, x = Pi.single i (1 : F) := by
  unfold stdB at hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, hi.symm⟩

theorem stdB_length (n : ℕ) : (stdB F n).length = n := by
  unfold stdB
  rw [List.length_ofFn]

theorem stdB_len {n : ℕ} : ∀ x ∈ stdB F n, dotB n x x = 1 := by
  intro x hx
  obtain ⟨i, rfl⟩ := mem_stdB hx
  rw [dotB_single_left, Pi.single_eq_same, mul_one]

theorem stdB_ortho (n : ℕ) : Ortho (dotB n) (stdB F n) := by
  refine ⟨?_, fun x hx => by rw [stdB_len x hx]; exact one_ne_zero⟩
  unfold stdB
  rw [List.pairwise_ofFn]
  intro i j hij
  rw [dotB_single_left, Pi.single_eq_of_ne (ne_of_lt hij), mul_zero]

theorem mem_lspan_stdB {n : ℕ} (v : Fin n → F) : v ∈ lspan F (stdB F n) := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : F) : Fin n → F) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro i _ hi
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi), smul_eq_mul, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hv]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply mem_lspan_of_mem
  unfold stdB
  rw [List.mem_ofFn]
  exact ⟨i, rfl⟩

/-- **Theorem 2 for a general symbol, in `F^n`.** -/
theorem theorem2_vectors (hs : IsSymbol h) [CharZero F] {n : ℕ} {u : Fin n → F}
    {cs : List (Fin n → F)} (ho : Ortho (dotB n) (u :: cs)) {N S : F} (hS : S ≠ 0)
    (hu : dotB n u u = N) (hcs : ∀ c ∈ cs, dotB n c c = S) :
    (cs.length + 1 = n → IsSquare (N * S ^ cs.length) ∧ RR h N S cs.length = 1) ∧
    (cs.length + 2 = n → RR h N S cs.length = 1) ∧
    (cs.length + 3 = n → IsSquare (-(N * S ^ cs.length)) → RR h N S cs.length = 1) := by
  have key := theorem2_abstract hs (dotB_isSymBil n) (stdB_ortho n) stdB_len ho
    (fun x _ => mem_lspan_stdB x) hS hu hcs
  rw [stdB_length] at key
  exact key

end OLHHasse
