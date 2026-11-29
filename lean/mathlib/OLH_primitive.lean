import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Adjoin.PowerBasis
import RulePrim

/-!
# The rule for `2^(2^k)` runs, for every `k ≥ 2`, without a hypothesis

`RuleMain.lean` proves the rule (an orthogonal Latin hypercube with `2^(2^k)` runs and
`2^(2^k) - 2` columns) from field data `OLH.PrimData k`.  `RulePrim.lean` (core Lean) reduces the
existence of such data to a short list of properties of a "model" of the field with `2^d`
elements, `d = 2^k - 1` (`OLH.primData_of_field`).  This file supplies the model from Mathlib:

* `K = GaloisField 2 d`, a field with `2^d` elements and of dimension `d` over `ZMod 2`;
* `g`, a generator of the cyclic group `Kˣ`: its order is `Q = 2^d - 1`, and every non-zero
  element of `K` is a power of `g` (`OLHPrim.exists_gen`);
* hence `g` generates `K` as an algebra over `ZMod 2` (`OLHPrim.adjoin_eq_top`), so
  `1, g, ..., g^(d-1)` is a basis (`PowerBasis.ofAdjoinEqTop`, `OLHPrim.exists_powerBasis`);
* `co i y` = the `i`-th coordinate of `y` in this basis, as a Boolean (`OLHPrim.co`);
* `g + 1 ≠ 0` (otherwise `g^2 = 1`, and the order of `g` would be at most 2), so `(g + 1)⁻¹` is a
  power `g^m`, and `g^(m+1) + g^m = 1`.

This is the only file of this project that imports Mathlib.

A remark on the statements.  In a file that imports Mathlib, `2 ^ n` for natural numbers is
elaborated with Mathlib's instance `Monoid.toNatPow`, which is definitionally equal to (but not
syntactically the same as) the power of core Lean.  The statement of `OLH.primData_exists` contains
no arithmetic at all, and `RulePrim.lean` has the core statements
`OLH.rule_of_field`, `OLH.kstar_of_field : Nonempty (PrimData k) → ...`; so the statements of
`OLH.rule_all` and `OLH.kstar_rule_all` below can also be read off from core Lean alone.
-/

noncomputable section

namespace OLHPrim

/-! ## `ZMod 2` and Booleans -/

theorem zmod2_zero_ne_one : ¬ ((0 : ZMod 2) = 1) := by decide

/-- Addition in `ZMod 2` is the exclusive or. -/
theorem zmod2_add (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  revert a b
  decide

theorem zmod2_eq (a b : ZMod 2) (h : decide (a = 1) = decide (b = 1)) : a = b := by
  revert a b
  decide

/-! ## Coordinates in a power basis -/

section Coordinates

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The `i`-th coordinate of `y` in the power basis `pb`, as a Boolean (`false` if `i ≥ pb.dim`). -/
def co (pb : PowerBasis (ZMod 2) K) (i : ℕ) (y : K) : Bool :=
  if h : i < pb.dim then decide (pb.basis.repr y ⟨i, h⟩ = 1) else false

theorem co_of_lt (pb : PowerBasis (ZMod 2) K) (i : ℕ) (y : K) (h : i < pb.dim) :
    co pb i y = decide (pb.basis.repr y ⟨i, h⟩ = 1) := by
  unfold co
  exact dif_pos h

theorem co_of_not_lt (pb : PowerBasis (ZMod 2) K) (i : ℕ) (y : K) (h : ¬ i < pb.dim) :
    co pb i y = false := by
  unfold co
  exact dif_neg h

/-- The coordinates are additive. -/
theorem co_add (pb : PowerBasis (ZMod 2) K) (i : ℕ) (x y : K) :
    co pb i (x + y) = xor (co pb i x) (co pb i y) := by
  by_cases h : i < pb.dim
  · rw [co_of_lt pb i (x + y) h, co_of_lt pb i x h, co_of_lt pb i y h,
      (pb.basis.repr).map_add x y, Finsupp.add_apply]
    exact zmod2_add _ _
  · rw [co_of_not_lt pb i (x + y) h, co_of_not_lt pb i x h, co_of_not_lt pb i y h]
    rfl

/-- The coordinates of the basis elements `gen ^ j`, `j < dim`. -/
theorem co_pow (pb : PowerBasis (ZMod 2) K) (i j : ℕ) (hi : i < pb.dim) (hj : j < pb.dim) :
    co pb i (pb.gen ^ j) = decide (i = j) := by
  have e : pb.gen ^ j = pb.basis ⟨j, hj⟩ := (pb.basis_eq_pow ⟨j, hj⟩).symm
  have r : pb.basis.repr (pb.basis ⟨j, hj⟩) ⟨i, hi⟩
      = if (⟨j, hj⟩ : Fin pb.dim) = ⟨i, hi⟩ then (1 : ZMod 2) else 0 :=
    pb.basis.repr_self_apply ⟨j, hj⟩ ⟨i, hi⟩
  rw [co_of_lt pb i (pb.gen ^ j) hi, e, r]
  by_cases hij : i = j
  · have hfin : (⟨j, hj⟩ : Fin pb.dim) = ⟨i, hi⟩ := Fin.ext hij.symm
    rw [if_pos hfin, decide_eq_true (rfl : (1 : ZMod 2) = 1), decide_eq_true hij]
  · have hne : ¬ ((⟨j, hj⟩ : Fin pb.dim) = ⟨i, hi⟩) :=
      fun h => hij (congrArg Fin.val h).symm
    rw [if_neg hne, decide_eq_false zmod2_zero_ne_one, decide_eq_false hij]

/-- An element is determined by its coordinates. -/
theorem co_inj (pb : PowerBasis (ZMod 2) K) (x y : K)
    (h : ∀ i : ℕ, i < pb.dim → co pb i x = co pb i y) : x = y := by
  apply pb.basis.repr.injective
  apply Finsupp.ext
  intro a
  have ha := h a.1 a.2
  rw [co_of_lt pb a.1 x a.2, co_of_lt pb a.1 y a.2] at ha
  exact zmod2_eq _ _ ha

end Coordinates

/-! ## A generator of the multiplicative group -/

/-- In a finite field there is an element of order `|K| - 1` whose powers are all the non-zero
elements. -/
theorem exists_gen (K : Type*) [Field K] [Finite K] :
    ∃ g : K, orderOf g = Nat.card K - 1 ∧ ∀ x : K, x ≠ 0 → ∃ n : ℕ, g ^ n = x := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨(u : K), ?_, ?_⟩
  · rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units]
  · intro x hx
    have hmem : Units.mk0 x hx ∈ Submonoid.powers u :=
      mem_powers_iff_mem_zpowers.mpr (hu (Units.mk0 x hx))
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (Units.mk0 x hx) u).mp hmem
    exact ⟨n, (Units.val_pow_eq_pow_val u n).symm.trans
      ((congrArg Units.val hn).trans (Units.val_mk0 hx))⟩

/-- `g ^ a = g ^ b` iff `a ≡ b` modulo the order of `g`. -/
theorem pow_eq_iff {K : Type*} [Field K] (g : K) (Q : ℕ) (hQ : 0 < Q) (hord : orderOf g = Q)
    (a b : ℕ) : g ^ a = g ^ b ↔ a % Q = b % Q := by
  have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [hord]; exact hQ)
  have h : g ^ a = g ^ b ↔ a % orderOf g = b % orderOf g := hfin.pow_inj_mod
  rw [hord] at h
  exact h

/-! ## The power basis of a generator -/

/-- If every non-zero element is a power of `g`, then `g` generates `K` as an algebra. -/
theorem adjoin_eq_top {K : Type*} [Field K] [Algebra (ZMod 2) K] (g : K)
    (hg : ∀ x : K, x ≠ 0 → ∃ n : ℕ, g ^ n = x) :
    Algebra.adjoin (ZMod 2) ({g} : Set K) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]
    exact zero_mem _
  · obtain ⟨n, rfl⟩ := hg x hx
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton g)) n

/-- If every non-zero element is a power of `g`, then `1, g, g^2, ...` is a power basis. -/
theorem exists_powerBasis {K : Type*} [Field K] [Algebra (ZMod 2) K] [Module.Finite (ZMod 2) K]
    (g : K) (hg : ∀ x : K, x ≠ 0 → ∃ n : ℕ, g ^ n = x) :
    ∃ pb : PowerBasis (ZMod 2) K, pb.gen = g :=
  ⟨PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite (ZMod 2) g) (adjoin_eq_top g hg),
    PowerBasis.ofAdjoinEqTop_gen _ _⟩

/-! ## The field data -/

/-- The model of `RulePrim.lean` from a power basis `1, g, ..., g^(d-1)` of a field over `ZMod 2`,
where `g` has order `Q` and every non-zero element is a power of `g`. -/
theorem primData_of_powerBasis {K : Type*} [Field K] [Algebra (ZMod 2) K] (k d Q : ℕ)
    (hk : 2 ≤ k) (hd : d = 2 ^ k - 1) (hQ : Q = 2 ^ d - 1)
    (pb : PowerBasis (ZMod 2) K) (hdim : pb.dim = d) (hord : orderOf pb.gen = Q)
    (hgen : ∀ x : K, x ≠ 0 → ∃ n : ℕ, pb.gen ^ n = x) : Nonempty (OLH.PrimData k) := by
  obtain ⟨hd3, hQ7⟩ := OLH.Prim.arith k hk d Q hd hQ
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hQ0 : 0 < Q := Nat.lt_of_lt_of_le (by decide) hQ7
  -- `g + 1 ≠ 0`: otherwise `g = -1`, `g ^ 2 = 1`, and the order of `g` is at most 2
  have hg1 : pb.gen + 1 ≠ 0 := by
    intro h0
    have hm1 : pb.gen = -1 := eq_neg_of_add_eq_zero_left h0
    have h2 : pb.gen ^ 2 = 1 := by rw [hm1, neg_one_sq]
    have hle : orderOf pb.gen ≤ 2 :=
      Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h2)
    rw [hord] at hle
    exact absurd (Nat.le_trans hQ7 hle) (by decide)
  -- `(g + 1)⁻¹ = g ^ m`
  obtain ⟨m, hm⟩ := hgen (pb.gen + 1)⁻¹ (inv_ne_zero hg1)
  have hrel : pb.gen ^ (m + 1) + pb.gen ^ m = pb.gen ^ 0 := by
    have e1 : pb.gen ^ (m + 1) + pb.gen ^ m = pb.gen ^ m * (pb.gen + 1) := by
      rw [pow_succ, mul_add, mul_one]
    rw [e1, hm, pow_zero]
    exact inv_mul_cancel₀ hg1
  refine OLH.primData_of_field k hk1 d Q hd hQ (0 : K) (fun x y => x + y)
    (fun y => pb.gen * y) (fun j => pb.gen ^ j) (co pb) m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact add_zero (0 : K)
  · intro x y
    exact mul_add pb.gen x y
  · intro j
    exact (pow_succ' pb.gen j).symm
  · intro i x y _
    exact co_add pb i x y
  · intro i j hi hj
    exact co_pow pb i j (Nat.lt_of_lt_of_eq hi hdim.symm) (Nat.lt_of_lt_of_eq hj hdim.symm)
  · intro x y h
    exact co_inj pb x y (fun i hi => h i (Nat.lt_of_lt_of_eq hi hdim))
  · intro a b
    exact pow_eq_iff pb.gen Q hQ0 hord a b
  · exact hrel

/-- Field data for every `k ≥ 2`, with `d` and `Q` as separate variables. -/
theorem primData_aux (k : ℕ) (hk : 2 ≤ k) (d Q : ℕ) (hd : d = 2 ^ k - 1) (hQ : Q = 2 ^ d - 1) :
    Nonempty (OLH.PrimData k) := by
  obtain ⟨hd3, _⟩ := OLH.Prim.arith k hk d Q hd hQ
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) hd3)
  have hcard : Nat.card (GaloisField 2 d) = 2 ^ d := GaloisField.card 2 d hd0
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 d) = d := GaloisField.finrank 2 hd0
  obtain ⟨g, hg1, hg2⟩ := exists_gen (GaloisField 2 d)
  obtain ⟨pb, hpb⟩ := exists_powerBasis g hg2
  have hdim : pb.dim = d := (PowerBasis.finrank pb).symm.trans hfr
  have hord : orderOf pb.gen = Q := by
    rw [hpb, hg1, hcard]
    exact hQ.symm
  have hgen : ∀ x : GaloisField 2 d, x ≠ 0 → ∃ n : ℕ, pb.gen ^ n = x := by
    rw [hpb]
    exact hg2
  exact primData_of_powerBasis k d Q hk hd hQ pb hdim hord hgen

end OLHPrim

end

/-! ## The final statements -/

/-- **Field data exist for every `k ≥ 2`** (hypotheses R1-R5 of the rule). -/
theorem OLH.primData_exists (k : Nat) (hk : 2 ≤ k) : Nonempty (OLH.PrimData k) :=
  OLHPrim.primData_aux k hk (2 ^ k - 1) (2 ^ (2 ^ k - 1) - 1) rfl rfl

/-- **The rule, for every `k ≥ 2`**: there is an orthogonal Latin hypercube with `2^(2^k)` runs
and `2^(2^k) - 2` columns. -/
theorem OLH.rule_all (k : Nat) (hk : 2 ≤ k) :
    ∃ rows : List (List Int), OLH.IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) rows :=
  OLH.rule_of_field k (Nat.le_trans (by decide) hk) (OLH.primData_exists k hk)

/-- **`k* = n - 2` for `n = 2^(2^k)`, `k ≥ 2`**: `n - 2` columns are possible and `n - 1` are not. -/
theorem OLH.kstar_rule_all (k : Nat) (hk : 2 ≤ k) :
    (∃ D : List (List Int), OLH.IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) D)
      ∧ ¬ ∃ D : List (List Int), OLH.IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 1) D :=
  OLH.kstar_of_field k (Nat.le_trans (by decide) hk) (OLH.primData_exists k hk)

#check @OLH.primData_exists
#check @OLH.rule_all
#check @OLH.kstar_rule_all
#print axioms OLH.primData_exists
#print axioms OLH.rule_all
#print axioms OLH.kstar_rule_all
