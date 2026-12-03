import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Theorem3.Field
import Theorem5.Bound

/-!
# The designs of Theorem 3 (a) attain the distance bound of Theorem 5

The design of the rule (`OLH.ruleDesign k D`, Theorem 3 (a)) has `n = 2^(2^k)` runs, the bit
vectors `δ :: ξ`, and `n - 2` columns.  Every column is a weighted sum of contrasts
`χ(ε :: w)` with `w ≠ 0`: the contrast of the functional `(1, 0)` is the only non-trivial one
that the rule does not use.  A contrast `χ(ε :: w)` with `w ≠ 0` sums to zero over the runs with
`δ = 0` and over the runs with `δ = 1` (`half_sum`), so every column sums to zero on each of
these two classes, and Theorem 5 (`OLHDist.two_distances`) applies:

* `rule_two_distances`: for `k ≥ 2` and all field data `D`, two runs with the same first bit
  are at squared distance `2S`, and two runs with different first bits at squared distance
  `2S(n - 2)/n`, the bound of Theorem 5.
* `rule_attains_all`: for every `k ≥ 2` there is an orthogonal Latin hypercube with
  `2^(2^k)` runs and `2^(2^k) - 2` columns in which no two runs are closer than the bound, and
  both distances occur.

That `w ≠ 0` for the functionals of the rule is `v_ne_zero`: the powers of the primitive
element are not zero.
-/

open Finset

namespace OLHDist

open OLH

theorem lsum_eq_sum : ∀ l : List ℤ, lsum l = l.sum
  | [] => rfl
  | a :: l => by rw [lsum, lsum_eq_sum l, List.sum_cons]

theorem chi_zeros (d : ℕ) (x : List Bool) : chi (List.replicate d false) x = 1 := by
  unfold chi
  rw [bdot_zeros]
  rfl

/-- A non-trivial contrast sums to zero. -/
theorem sum_chi (d : ℕ) (w : List Bool) (hw : w.length = d)
    (hne : w ≠ List.replicate d false) : ((allBits d).map (fun ξ => chi w ξ)).sum = 0 := by
  have h := chi_sum d w (List.replicate d false) hw (by simp)
  simp only [hne, ↓reduceIte] at h
  rw [lsum_eq_sum] at h
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro ξ _
  rw [chi_zeros, mul_one]

/-- A column whose functionals are `ε :: w` with `w ≠ 0` sums to zero over the runs with a
given first bit. -/
theorem half_sum (d : ℕ) (b : Bool) : ∀ s : List (ℤ × List Bool),
    (∀ a ∈ s, ∃ ε w, a.2 = ε :: w ∧ w.length = d ∧ w ≠ List.replicate d false) →
    ((allBits d).map (fun ξ => colval s (b :: ξ))).sum = 0
  | [], _ => by
      have e : (fun ξ : List Bool => colval [] (b :: ξ)) = fun _ => 0 := by
        funext ξ
        rfl
      rw [e]
      simp
  | a :: s, h => by
      have ih := half_sum d b s (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
      obtain ⟨ε, w, e, hw, hne⟩ := h a List.mem_cons_self
      have e1 : (fun ξ : List Bool => colval (a :: s) (b :: ξ)) =
          fun ξ => a.1 * chi a.2 (b :: ξ) + colval s (b :: ξ) := by
        funext ξ
        rfl
      have e2 : ((allBits d).map (fun ξ => chi a.2 (b :: ξ))).sum = 0 := by
        rw [e]
        cases b
        · have e3 : (fun ξ : List Bool => chi (ε :: w) (false :: ξ)) = fun ξ => chi w ξ := by
            funext ξ
            exact chi_cons_false ε w ξ
          rw [e3]
          exact sum_chi d w hw hne
        · have e3 : (fun ξ : List Bool => chi (ε :: w) (true :: ξ)) =
              fun ξ => (if ε then -1 else 1) * chi w ξ := by
            funext ξ
            exact chi_cons_true ε w ξ
          rw [e3, List.sum_map_mul_left, sum_chi d w hw hne, mul_zero]
      rw [e1, List.sum_map_add, ih, add_zero, List.sum_map_mul_left, e2, mul_zero]

/-! ## The functionals of the rule -/

theorem mem_spec (v : ℕ → List Bool) (h κ : ℕ) (A B : List (ℤ × ℕ)) (j : ℕ)
    (a : ℤ × List Bool) (ha : a ∈ spec v h κ A B j) : ∃ ε j', a.2 = ε :: v j' := by
  unfold spec at ha
  rcases List.mem_append.mp ha with h1 | h1
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1
    exact ⟨false, _, rfl⟩
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1
    exact ⟨true, _, rfl⟩

theorem mem_ruleSpecs (v : ℕ → List Bool) (h κ Q : ℕ) (p q : List ℤ)
    (s : List (ℤ × List Bool)) (hs : s ∈ ruleSpecs v h κ Q p q) (a : ℤ × List Bool)
    (ha : a ∈ s) : ∃ ε j', a.2 = ε :: v j' := by
  unfold ruleSpecs at hs
  rcases List.mem_append.mp hs with h1 | h1
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
    exact mem_spec v h κ _ _ j a ha
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
    exact mem_spec v h κ _ _ j a ha

theorem bdot_comm : ∀ (a b : List Bool), bdot a b = bdot b a
  | [], b => by rw [bdot_nil_left, bdot_nil_right]
  | _ :: _, [] => by rw [bdot_nil_left, bdot_nil_right]
  | a :: as, b :: bs => by simp [bdot, bdot_comm as bs, Bool.and_comm]

/-- The powers of the primitive element are not zero. -/
theorem v_ne_zero (k : ℕ) (hk : 2 ≤ k) (D : PrimData k) (a : ℕ) :
    D.v a ≠ List.replicate (2 ^ k - 1) false := by
  intro h0
  have h1 : D.v (a + 1) = List.replicate (2 ^ k - 1) false := by
    apply ext_getD (2 ^ k - 1) _ _ (D.len_v (a + 1)) (by simp)
    intro i hi
    have h2 := D.adj_U a (unitv (2 ^ k - 1) i) (Prim.length_unitv _ _)
    rw [h0, bdot_zeros, bdot_comm, bdot_unitv _ i _ hi] at h2
    rw [h2, Prim.getD_zeros]
  have h3 := (D.v_eq_iff (a + 1) a).mp (h1.trans h0.symm)
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h8 : 2 ^ 3 ≤ 2 ^ (2 ^ k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ : 2 ≤ 2 ^ (2 ^ k - 1) - 1 := by omega
  have hdvd : (2 ^ (2 ^ k - 1) - 1) ∣ (a + 1 - a) :=
    (Nat.modEq_iff_dvd' (Nat.le_succ a)).mp h3.symm
  rw [Nat.add_sub_cancel_left] at hdvd
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-! ## Runs and classes -/

/-- The run with the number `i`. -/
def run (m i : ℕ) : List Bool := (allBits m).getD i []

/-- The class of the run `i`: its first bit. -/
def halfOf (m i : ℕ) : ℕ := if (run m i).headD false then 1 else 0

theorem sum_runs (m : ℕ) (Φ : List Bool → ℤ) :
    ∑ j ∈ range (2 ^ m), Φ (run m j) = ((allBits m).map Φ).sum := by
  rw [← list_sum_range]
  congr 1
  conv_rhs => rw [← range_map_getD (allBits m) []]
  rw [List.map_map, length_allBits]
  rfl

theorem sum_allBits_succ (d : ℕ) (Φ : List Bool → ℤ) :
    ((allBits (d + 1)).map Φ).sum =
      ((allBits d).map (fun ξ => Φ (false :: ξ))).sum
        + ((allBits d).map (fun ξ => Φ (true :: ξ))).sum := by
  show (((allBits d).map (fun x => false :: x) ++ (allBits d).map (fun x => true :: x)).map Φ).sum
    = _
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

theorem halfOf_zero (d : ℕ) : halfOf (d + 1) 0 = 0 := by
  have hpos : 0 < (allBits d).length := by rw [length_allBits]; exact Nat.two_pow_pos d
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos hpos
  unfold halfOf run
  show (if ((((allBits d).map (fun x => false :: x) ++ (allBits d).map (fun x => true :: x)).getD
    0 []).headD false) then 1 else 0) = 0
  rw [hx]
  rfl

theorem halfOf_one (d : ℕ) (hd : 1 ≤ d) : halfOf (d + 1) 1 = 0 := by
  have hl : (allBits d).length = 2 ^ d := length_allBits d
  have h2 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos (l := allBits d) (by rw [hl]; omega)
  have hxs : 0 < xs.length := by
    have := hl
    rw [hx, List.length_cons] at this
    omega
  obtain ⟨y, ys, hy⟩ := List.exists_cons_of_length_pos hxs
  unfold halfOf run
  show (if ((((allBits d).map (fun x => false :: x) ++ (allBits d).map (fun x => true :: x)).getD
    1 []).headD false) then 1 else 0) = 0
  rw [hx, hy]
  rfl

theorem halfOf_pow (d : ℕ) : halfOf (d + 1) (2 ^ d) = 1 := by
  have hl : (allBits d).length = 2 ^ d := length_allBits d
  have hpos : 0 < (allBits d).length := by rw [hl]; exact Nat.two_pow_pos d
  have e : ((allBits d).map (fun x => false :: x) ++ (allBits d).map (fun x => true :: x))[2 ^ d]?
      = ((allBits d).map (fun x => true :: x))[0]? := by
    rw [List.getElem?_append_right (by rw [List.length_map, hl]), List.length_map, hl,
      Nat.sub_self]
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos hpos
  unfold halfOf run
  show (if ((((allBits d).map (fun x => false :: x) ++ (allBits d).map (fun x => true :: x)).getD
    (2 ^ d) []).headD false) then 1 else 0) = 1
  rw [List.getD_eq_getElem?_getD, e, hx]
  rfl

theorem ent_design (m : ℕ) (specs : List (List (ℤ × List Bool))) {j : ℕ} (hj : j < 2 ^ m)
    (l : ℕ) :
    ent (design m specs) j l = (specs.map (fun s => colval s (run m j))).getD l 0 := by
  have hj' : j < (allBits m).length := by rw [length_allBits]; exact hj
  unfold ent design run
  simp [List.getD_eq_getElem?_getD, hj']

/-- A design whose columns use only functionals `ε :: w` with `w ≠ 0`, with `2^(d+1)` runs and
`2^(d+1) - 2` columns: two runs with the same first bit are at squared distance `2S`, two
runs with different first bits at squared distance `2kS/n`. -/
theorem design_two_distances (d K : ℕ) (specs : List (List (ℤ × List Bool)))
    (hK : specs.length = K) (hK2 : K + 2 = 2 ^ (d + 1))
    (h : IsOLH (2 ^ (d + 1)) K (design (d + 1) specs))
    (hfun : ∀ s ∈ specs, ∀ a ∈ s,
      ∃ ε w, a.2 = ε :: w ∧ w.length = d ∧ w ≠ List.replicate d false) :
    ∀ i j, i < 2 ^ (d + 1) → j < 2 ^ (d + 1) → i ≠ j →
      (halfOf (d + 1) i = halfOf (d + 1) j →
        3 * sqdist ((design (d + 1) specs).getD i []) ((design (d + 1) specs).getD j []) =
          2 * ((2 ^ (d + 1) : ℕ) : ℤ) * ((((2 ^ (d + 1) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (halfOf (d + 1) i ≠ halfOf (d + 1) j →
        3 * sqdist ((design (d + 1) specs).getD i []) ((design (d + 1) specs).getD j []) =
          2 * (K : ℤ) * ((((2 ^ (d + 1) : ℕ) : ℤ)) ^ 2 - 1)) := by
  have hn2 : 2 ≤ 2 ^ (d + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN := colN_pos (2 ^ (d + 1)) hn2
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
  have hc01 : ∀ i, halfOf (d + 1) i = 0 ∨ halfOf (d + 1) i = 1 := by
    intro i
    unfold halfOf
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- the size of a class
  have hs : ∀ i ∈ range (2 ^ (d + 1)), ∑ j ∈ range (2 ^ (d + 1)),
      (if halfOf (d + 1) j = halfOf (d + 1) i then (1 : ℤ) else 0) = (2 ^ d : ℕ) := by
    intro i _
    have e := sum_runs (d + 1)
      (fun x => if (if x.headD false then 1 else 0) = halfOf (d + 1) i then (1 : ℤ) else 0)
    have e' : ∑ j ∈ range (2 ^ (d + 1)),
        (if halfOf (d + 1) j = halfOf (d + 1) i then (1 : ℤ) else 0) =
        ∑ j ∈ range (2 ^ (d + 1)), (fun x : List Bool =>
          if (if x.headD false then 1 else 0) = halfOf (d + 1) i then (1 : ℤ) else 0)
          (run (d + 1) j) := rfl
    rw [e', e, sum_allBits_succ]
    rcases hc01 i with c | c <;> rw [c] <;> simp [length_allBits]
  -- every column sums to zero on every class
  have hg : ∀ l ∈ range K, ∀ i ∈ range (2 ^ (d + 1)), ∑ j ∈ range (2 ^ (d + 1)),
      (if halfOf (d + 1) j = halfOf (d + 1) i then ent (design (d + 1) specs) j l else 0) = 0 := by
    intro l hl i _
    have hl' : l < specs.length := by rw [hK]; exact mem_range.mp hl
    have e' : ∑ j ∈ range (2 ^ (d + 1)),
        (if halfOf (d + 1) j = halfOf (d + 1) i then ent (design (d + 1) specs) j l else 0) =
        ∑ j ∈ range (2 ^ (d + 1)), (fun x : List Bool =>
          if (if x.headD false then 1 else 0) = halfOf (d + 1) i then colval specs[l] x else 0)
          (run (d + 1) j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ent_design (d + 1) specs (mem_range.mp hj) l]
      have e2 : (specs.map (fun s => colval s (run (d + 1) j))).getD l 0 =
          colval specs[l] (run (d + 1) j) := by
        simp [List.getD_eq_getElem?_getD, hl']
      rw [e2]
      rfl
    have e := sum_runs (d + 1) (fun x : List Bool =>
      if (if x.headD false then 1 else 0) = halfOf (d + 1) i then colval specs[l] x else 0)
    rw [e', e, sum_allBits_succ]
    have h0 := half_sum d false specs[l] (hfun _ (List.getElem_mem hl'))
    have h1 := half_sum d true specs[l] (hfun _ (List.getElem_mem hl'))
    rcases hc01 i with c | c <;> rw [c] <;> simp [h0, h1]
  have hns : (((2 ^ d : ℕ) : ℤ)) * ((((2 ^ (d + 1) : ℕ) : ℤ)) - (K : ℤ)) =
      ((2 ^ (d + 1) : ℕ) : ℤ) := by
    have e : ((2 ^ (d + 1) : ℕ) : ℤ) = (K : ℤ) + 2 := by exact_mod_cast hK2.symm
    rw [e]
    have e2 : ((2 ^ d : ℕ) : ℤ) * 2 = (K : ℤ) + 2 := by
      rw [← e]
      exact_mod_cast hpow.symm
    linarith
  have htd := two_distances (2 ^ (d + 1)) K (ent (design (d + 1) specs)) (colN (2 ^ (d + 1)))
    (olh_orth h) (halfOf (d + 1)) (2 ^ d) hs hg hN (Nat.two_pow_pos d) hns
  intro i j hi hj hij
  have h3 := three_colN (2 ^ (d + 1))
  have hn0 : (0 : ℤ) < ((2 ^ (d + 1) : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 2 ^ (d + 1))
  obtain ⟨hsame, hdiff⟩ := htd i (mem_range.mpr hi) j (mem_range.mpr hj) hij
  rw [olh_sqdist h i j hi hj]
  constructor
  · intro hc
    rw [hsame hc]
    linarith
  · intro hc
    have e := hdiff hc
    have e2 : ((2 ^ (d + 1) : ℕ) : ℤ) * (3 * E K (ent (design (d + 1) specs)) i j) =
        ((2 ^ (d + 1) : ℕ) : ℤ) * (2 * (K : ℤ) * ((((2 ^ (d + 1) : ℕ) : ℤ)) ^ 2 - 1)) := by
      calc ((2 ^ (d + 1) : ℕ) : ℤ) * (3 * E K (ent (design (d + 1) specs)) i j)
          = 3 * (((2 ^ (d + 1) : ℕ) : ℤ) * E K (ent (design (d + 1) specs)) i j) := by ring
        _ = 3 * (2 * (K : ℤ) * colN (2 ^ (d + 1))) := by rw [e]
        _ = 2 * (K : ℤ) * (3 * colN (2 ^ (d + 1))) := by ring
        _ = 2 * (K : ℤ) * (((2 ^ (d + 1) : ℕ) : ℤ) * ((((2 ^ (d + 1) : ℕ) : ℤ)) ^ 2 - 1)) := by
            rw [h3]
        _ = _ := by ring
    exact mul_left_cancel₀ (ne_of_gt hn0) e2

/-! ## The designs of the rule -/

/-- **Two distances.**  For `k ≥ 2` and all field data `D`, two runs of the design of the rule
with the same first bit are at squared distance `2S`, and two runs with different first bits
at squared distance `2S(n - 2)/n`, where `n = 2^(2^k)`. -/
theorem rule_two_distances (k : ℕ) (hk : 2 ≤ k) (D : PrimData k) :
    ∀ i j, i < 2 ^ (2 ^ k) → j < 2 ^ (2 ^ k) → i ≠ j →
      (halfOf (2 ^ k) i = halfOf (2 ^ k) j →
        3 * sqdist ((ruleDesign k D).getD i []) ((ruleDesign k D).getD j []) =
          2 * ((2 ^ (2 ^ k) : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (halfOf (2 ^ k) i ≠ halfOf (2 ^ k) j →
        3 * sqdist ((ruleDesign k D).getD i []) ((ruleDesign k D).getD j []) =
          2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hd : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel h1
  have holh := ruleDesign_isOLH k (by omega) D
  have e3 : 2 ^ (2 ^ k) = 2 ^ (2 ^ k - 1) * 2 := by
    conv_lhs => rw [← hd]
    exact pow_succ 2 _
  have hpos := Nat.two_pow_pos (2 ^ k - 1)
  have hlen : (ruleSpecs D.v (2 ^ (k - 1)) (2 ^ (k - 1) - 1) (2 ^ (2 ^ k - 1) - 1)
      (weights (k - 1)).1 (weights (k - 1)).2).length = 2 ^ (2 ^ k) - 2 := by
    simp [ruleSpecs]
    omega
  have hK2 : 2 ^ (2 ^ k) - 2 + 2 = 2 ^ (2 ^ k - 1 + 1) := by
    rw [hd]
    omega
  have key := design_two_distances (2 ^ k - 1) (2 ^ (2 ^ k) - 2)
    (ruleSpecs D.v (2 ^ (k - 1)) (2 ^ (k - 1) - 1) (2 ^ (2 ^ k - 1) - 1)
      (weights (k - 1)).1 (weights (k - 1)).2) hlen hK2 (by rw [hd]; exact holh)
    (fun s hs a ha => by
      obtain ⟨ε, j', e⟩ := mem_ruleSpecs _ _ _ _ _ _ s hs a ha
      exact ⟨ε, D.v j', e, D.len_v j', v_ne_zero k hk D j'⟩)
  rw [hd] at key
  exact key

/-- No two runs of a design of the rule are closer than the bound of Theorem 5. -/
theorem rule_attains (k : ℕ) (hk : 2 ≤ k) (D : PrimData k) :
    ∀ i j, i < 2 ^ (2 ^ k) → j < 2 ^ (2 ^ k) → i ≠ j →
      2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1) ≤
        3 * sqdist ((ruleDesign k D).getD i []) ((ruleDesign k D).getD j []) := by
  intro i j hi hj hij
  obtain ⟨h1, h2⟩ := rule_two_distances k hk D i j hi hj hij
  by_cases hc : halfOf (2 ^ k) i = halfOf (2 ^ k) j
  · rw [h1 hc]
    have hcast : ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) ≤ ((2 ^ (2 ^ k) : ℕ) : ℤ) := by
      exact_mod_cast Nat.sub_le _ _
    have hn1 : (1 : ℤ) ≤ ((2 ^ (2 ^ k) : ℕ) : ℤ) := by
      exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 ^ k))
    have hsq : (0 : ℤ) ≤ (((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcast hsq
    linarith
  · rw [h2 hc]

/-- The bound is attained: the first run and the first run of the second half are at squared
distance exactly `2S(n - 2)/n`. -/
theorem rule_attained (k : ℕ) (hk : 2 ≤ k) (D : PrimData k) :
    ∃ i j, i < 2 ^ (2 ^ k) ∧ j < 2 ^ (2 ^ k) ∧ i ≠ j ∧
      3 * sqdist ((ruleDesign k D).getD i []) ((ruleDesign k D).getD j []) =
        2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hd : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel h1
  have e3 : 2 ^ (2 ^ k) = 2 ^ (2 ^ k - 1) * 2 := by
    conv_lhs => rw [← hd]
    exact pow_succ 2 _
  have hpos := Nat.two_pow_pos (2 ^ k - 1)
  have z0 := halfOf_zero (2 ^ k - 1)
  have z1 := halfOf_pow (2 ^ k - 1)
  rw [hd] at z0 z1
  refine ⟨0, 2 ^ (2 ^ k - 1), by omega, by omega, by omega, ?_⟩
  refine (rule_two_distances k hk D 0 (2 ^ (2 ^ k - 1)) (by omega) (by omega) (by omega)).2 ?_
  rw [z0, z1]
  decide

/-- The larger distance occurs as well: the first two runs are at squared distance `2S`. -/
theorem rule_same_class (k : ℕ) (hk : 2 ≤ k) (D : PrimData k) :
    ∃ i j, i < 2 ^ (2 ^ k) ∧ j < 2 ^ (2 ^ k) ∧ i ≠ j ∧
      3 * sqdist ((ruleDesign k D).getD i []) ((ruleDesign k D).getD j []) =
        2 * ((2 ^ (2 ^ k) : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1) := by
  have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hd : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have z0 := halfOf_zero (2 ^ k - 1)
  have z1 := halfOf_one (2 ^ k - 1) (by omega)
  rw [hd] at z0 z1
  refine ⟨0, 1, by omega, by omega, by omega, ?_⟩
  refine (rule_two_distances k hk D 0 1 (by omega) (by omega) (by omega)).1 ?_
  rw [z0, z1]

/-- **Theorem 3 (a) and the distance bound.**  For every `k ≥ 2` there is an orthogonal Latin
hypercube with `n = 2^(2^k)` runs and `n - 2` columns in which every two runs are at squared
distance `2S` or `2S(n - 2)/n`, no two runs are closer than `2S(n - 2)/n`, the bound of
Theorem 5, two runs are at exactly this distance, and two runs are at squared distance `2S`. -/
theorem rule_attains_all (k : ℕ) (hk : 2 ≤ k) :
    ∃ rows : List (List ℤ), IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) rows ∧
      (∀ i j, i < 2 ^ (2 ^ k) → j < 2 ^ (2 ^ k) → i ≠ j →
        3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k) : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1) ∨
          3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (∀ i j, i < 2 ^ (2 ^ k) → j < 2 ^ (2 ^ k) → i ≠ j →
        2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1) ≤
          3 * sqdist (rows.getD i []) (rows.getD j [])) ∧
      (∃ i j, i < 2 ^ (2 ^ k) ∧ j < 2 ^ (2 ^ k) ∧ i ≠ j ∧
        3 * sqdist (rows.getD i []) (rows.getD j []) =
          2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (∃ i j, i < 2 ^ (2 ^ k) ∧ j < 2 ^ (2 ^ k) ∧ i ≠ j ∧
        3 * sqdist (rows.getD i []) (rows.getD j []) =
          2 * ((2 ^ (2 ^ k) : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) := by
  obtain ⟨D⟩ := primData_exists k hk
  refine ⟨ruleDesign k D, ruleDesign_isOLH k (by omega) D, ?_, rule_attains k hk D,
    rule_attained k hk D, rule_same_class k hk D⟩
  intro i j hi hj hij
  obtain ⟨h1, h2⟩ := rule_two_distances k hk D i j hi hj hij
  by_cases hc : halfOf (2 ^ k) i = halfOf (2 ^ k) j
  · exact Or.inl (h1 hc)
  · exact Or.inr (h2 hc)

end OLHDist
