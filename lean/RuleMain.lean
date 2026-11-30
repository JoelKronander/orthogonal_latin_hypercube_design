import RuleLatin
/-!
# The rule: an orthogonal Latin hypercube with `2^(2^k)` runs and `2^(2^k) - 2` columns

Notation: `m = 2^k`, `h = m/2`, `d = m - 1`, `Q = 2^d - 1`, `n = 2^m`.

* `PrimData k`: the field data (the powers `v j` of a primitive element of `F_(2^d)` in the
  polynomial basis, the exponent `kappa`, and the transpose `U` of multiplication by the primitive
  element), with the properties (R1)-(R5) used in the proof.
* `ruleDesign k D`: the design.  The runs are all bit vectors `δ :: ξ` of length `m`; for `j < Q`
  there are two columns,
    `spec1 j = Σ_{e<h}   p_e  χ(false :: v (j + (h-1-e))) + Σ_{e<h} (-q_e) χ(true :: v (j + κ + e))`,
    `spec2 j = Σ_{e<h}   q_e  χ(false :: v (j + (h-1-e))) + Σ_{e<h}   p_e  χ(true :: v (j + κ + e))`,
  where `(p, q) = weights (k - 1)` and `χ y x = (-1)^<y,x>`.
* `ruleDesign_isOLH`: `ruleDesign k D` is an orthogonal Latin hypercube with `2^(2^k)` runs and
  `2^(2^k) - 2` columns, for every `k ≥ 1` and every `D : PrimData k`.
* `rule_general`: the same as an existence statement.

Remarks on the packaging of the hypotheses.
* (R5) is stated with `U` only: `U` maps vectors of length `d` to vectors of length `d`, is
  injective on them, and `<v (j+1), ξ> = <v j, U ξ>`.  On the finite set of vectors of length `d`
  this is the same as having a two-sided inverse `U'`; see `inj_of_left_inverse`.
* In `spec1`, `spec2` the term with weight `p_e` (resp. `q_e`) is listed at position `e`, with
  functional `false :: v (j + (h-1-e))`; this is the sum `Σ_f p_(h-1-f) χ(false :: v (j+f))` in a
  different order of summation.

Core Lean 4 only.
-/
namespace OLH

/-! ## Bit vectors -/

/-- The `j`-th unit vector of length `d` (all `false` if `j ≥ d`). -/
def unitv : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, 0 => true :: List.replicate d false
  | d + 1, j + 1 => false :: unitv d j

/-- Coordinatewise sum mod 2 (truncated to the shorter list). -/
def vxor : List Bool → List Bool → List Bool
  | a :: as, b :: bs => xor a b :: vxor as bs
  | _, _ => []

theorem bdot_nil_left (ξ : List Bool) : bdot [] ξ = false := by cases ξ <;> rfl
theorem bdot_nil_right (y : List Bool) : bdot y [] = false := by cases y <;> rfl

theorem bdot_zeros : ∀ (d : Nat) (ξ : List Bool), bdot (List.replicate d false) ξ = false
  | 0, ξ => by simp [bdot_nil_left]
  | d + 1, [] => by simp [bdot_nil_right]
  | d + 1, b :: ξ => by simp [List.replicate_succ, bdot, bdot_zeros d ξ]

theorem bdot_unitv : ∀ (d j : Nat) (ξ : List Bool), j < d → bdot (unitv d j) ξ = ξ.getD j false
  | 0, j, ξ, h => by omega
  | d + 1, 0, [], _ => by simp [bdot_nil_right]
  | d + 1, 0, b :: ξ, _ => by simp [unitv, bdot, bdot_zeros]
  | d + 1, j + 1, [], _ => by simp [bdot_nil_right]
  | d + 1, j + 1, b :: ξ, h => by simp [unitv, bdot, bdot_unitv d j ξ (by omega)]

theorem bdot_vxor : ∀ (y y' ξ : List Bool), y.length = y'.length →
    bdot (vxor y y') ξ = xor (bdot y ξ) (bdot y' ξ)
  | [], [], ξ, _ => by simp [vxor, bdot_nil_left]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: y, a' :: y', [], _ => by simp [bdot_nil_right]
  | a :: y, a' :: y', b :: ξ, h => by
      simp only [vxor, bdot, bdot_vxor y y' ξ (by simpa using h)]
      cases a <;> cases a' <;> cases b <;> cases bdot y ξ <;> cases bdot y' ξ <;> rfl

theorem ext_getD (n : Nat) (l l' : List Bool) (hl : l.length = n) (hl' : l'.length = n)
    (h : ∀ i : Nat, i < n → l.getD i false = l'.getD i false) : l = l' := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have := h i (by omega)
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-! ## The field data -/

/-- Field data for `m = 2^k`: with `d = 2^k - 1`, `h = 2^(k-1)`, `Q = 2^d - 1`.

* `len_v` (R1): every `v j` is a bit vector of length `d`.
* `unit_v` (R2): `v j` is the `j`-th unit vector for `j < d`.
* `v_eq_iff` (R3): `v a = v b` exactly when `a ≡ b (mod Q)`.
* `rec_v` (R4): `v (κ+1+j) + v (κ+j) = v (h+j)`.
* `len_U`, `inj_U`, `adj_U` (R5): `U` maps vectors of length `d` to vectors of length `d`,
  injectively, and `<v (j+1), ξ> = <v j, U ξ>`. -/
structure PrimData (k : Nat) where
  v : Nat → List Bool
  kappa : Nat
  U : List Bool → List Bool
  len_v : ∀ j : Nat, (v j).length = 2 ^ k - 1
  unit_v : ∀ j : Nat, j < 2 ^ k - 1 → v j = unitv (2 ^ k - 1) j
  v_eq_iff : ∀ a b : Nat, v a = v b ↔ a % (2 ^ (2 ^ k - 1) - 1) = b % (2 ^ (2 ^ k - 1) - 1)
  rec_v : ∀ j : Nat, vxor (v (kappa + 1 + j)) (v (kappa + j)) = v (2 ^ (k - 1) + j)
  len_U : ∀ ξ : List Bool, ξ.length = 2 ^ k - 1 → (U ξ).length = 2 ^ k - 1
  inj_U : ∀ ξ ξ' : List Bool, ξ.length = 2 ^ k - 1 → ξ'.length = 2 ^ k - 1 → U ξ = U ξ' → ξ = ξ'
  adj_U : ∀ (j : Nat) (ξ : List Bool), ξ.length = 2 ^ k - 1 → bdot (v (j + 1)) ξ = bdot (v j) (U ξ)

/-- A map with a left inverse on the vectors of length `d` is injective there: so `inj_U` holds
whenever `U` has an inverse `U'` as in the usual statement of (R5). -/
theorem inj_of_left_inverse (d : Nat) (U U' : List Bool → List Bool)
    (h : ∀ ξ : List Bool, ξ.length = d → U' (U ξ) = ξ) :
    ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ' := by
  intro ξ ξ' h1 h2 e
  rw [← h ξ h1, ← h ξ' h2, e]

/-! ## Congruences -/

theorem mod_eq_iff (Q a b : Nat) : a % Q = b % Q ↔ ∃ x y : Nat, a + Q * x = b + Q * y := by
  constructor
  · intro h
    refine ⟨b / Q, a / Q, ?_⟩
    have ha := Nat.mod_add_div a Q
    have hb := Nat.mod_add_div b Q
    omega
  · rintro ⟨x, y, h⟩
    have h1 := Nat.add_mul_mod_self_left a Q x
    have h2 := Nat.add_mul_mod_self_left b Q y
    rw [h] at h1
    rw [← h1, h2]

theorem add_mod_cancel_iff (Q a b c : Nat) : (a + c) % Q = (b + c) % Q ↔ a % Q = b % Q := by
  rw [mod_eq_iff, mod_eq_iff]
  constructor
  · rintro ⟨x, y, h⟩; exact ⟨x, y, by omega⟩
  · rintro ⟨x, y, h⟩; exact ⟨x, y, by omega⟩

theorem mod_small (Q a : Nat) (ha : a < 2 * Q) : a % Q = if a < Q then a else a - Q := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem mod_eq_small (Q a b : Nat) (ha : a < 2 * Q) (hb : b < 2 * Q) :
    a % Q = b % Q ↔ (a = b ∨ a = b + Q ∨ b = a + Q) := by
  rw [mod_small Q a ha, mod_small Q b hb]
  split <;> split <;> omega

/-- `j + e ≡ j' + e' (mod Q)` as a Boolean relation between `e` and `e'`. -/
def cong (Q j j' : Nat) (e e' : Nat) : Bool := decide ((j + e) % Q = (j' + e') % Q)

theorem cong_symm (Q j j' e e' : Nat) : cong Q j j' e e' = cong Q j' j e' e := by
  unfold cong
  exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩

/-! ## Designs given by a list of column specifications -/

/-- The design whose runs are the bit vectors of length `m` and whose columns are given by `specs`. -/
def design (m : Nat) (specs : List (List (Int × List Bool))) : List (List Int) :=
  (allBits m).map (fun x => specs.map (fun s => colval s x))

theorem col_design (m : Nat) (specs : List (List (Int × List Bool))) (c : Nat)
    (hc : c < specs.length) : col (design m specs) c = (allBits m).map (colval specs[c]) := by
  unfold col design
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  simp [List.getD_eq_getElem?_getD, hc]

theorem design_isOLH (m K : Nat) (specs : List (List (Int × List Bool))) (hK : specs.length = K)
    (hfun : ∀ s ∈ specs, ∀ a ∈ s, a.2.length = m)
    (hlat : ∀ s ∈ specs, ((allBits m).map (colval s)).Perm (levels (2 ^ m)))
    (horth : ∀ (i j : Nat) (hi : i < specs.length) (hj : j < specs.length), i ≠ j →
      ipG eqB specs[i] specs[j] = 0) :
    IsOLH (2 ^ m) K (design m specs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [design, length_allBits]
  · intro r hr
    simp only [design, List.mem_map] at hr
    obtain ⟨x, _, rfl⟩ := hr
    simp [hK]
  · intro j hj
    rw [col_design m specs j (by omega)]
    exact hlat _ (List.getElem_mem _)
  · intro i hi j hj hij
    rw [col_design m specs i (by omega), col_design m specs j (by omega),
      dot_colval m _ _ (hfun _ (List.getElem_mem _)) (hfun _ (List.getElem_mem _)),
      horth i j (by omega) (by omega) hij]
    simp

/-! ## The column specifications of the rule -/

/-- The column with weights `A` on the functionals `false :: v (j + (h-1-i))` and weights `B` on the
functionals `true :: v (j + κ + e)`; `A` and `B` are lists of (weight, position). -/
def spec (v : Nat → List Bool) (h κ : Nat) (A B : List (Int × Nat)) (j : Nat) :
    List (Int × List Bool) :=
  A.map (fun a => (a.1, false :: v (j + (h - 1 - a.2))))
    ++ B.map (fun b => (b.1, true :: v (j + κ + b.2)))

theorem ipG_map_map {α β γ δ : Type} (R : γ → δ → Bool) (R' : α → β → Bool) (g : α → γ)
    (g' : β → δ) (A : List (Int × α)) (B : List (Int × β))
    (hR : ∀ a ∈ A, ∀ b ∈ B, R (g a.2) (g' b.2) = R' a.2 b.2) :
    ipG R (A.map (fun a => (a.1, g a.2))) (B.map (fun b => (b.1, g' b.2))) = ipG R' A B := by
  rw [ipG_key_left R g, ipG_key_right (fun x y => R (g x) y) g']
  exact ipG_congr _ _ _ _ hR

/-- The inner product of two columns of the rule, in terms of the positions. -/
theorem ip_spec (Q h κ : Nat) (v : Nat → List Bool)
    (hv : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q)
    (A B A' B' : List (Int × Nat)) (hA : ∀ a ∈ A, a.2 < h) (hA' : ∀ a ∈ A', a.2 < h)
    (j j' : Nat) :
    ipG eqB (spec v h κ A B j) (spec v h κ A' B' j')
      = ipG (cong Q j j') A' A + ipG (cong Q j j') B B' := by
  unfold spec
  rw [ipG_append_left, ipG_append_right, ipG_append_right]
  have t1 : ipG eqB (A.map (fun a => (a.1, false :: v (j + (h - 1 - a.2)))))
      (A'.map (fun a => (a.1, false :: v (j' + (h - 1 - a.2))))) = ipG (cong Q j j') A' A := by
    rw [ipG_swap (cong Q j j') A' A]
    refine ipG_map_map eqB _ (fun i => false :: v (j + (h - 1 - i)))
      (fun i => false :: v (j' + (h - 1 - i))) A A' (fun a ha b hb => ?_)
    have h1 := hA a ha
    have h2 := hA' b hb
    unfold eqB cong
    apply decide_eq_decide.mpr
    have e1 : j + (h - 1 - a.2) + (a.2 + b.2) = (j + b.2) + (h - 1) := by omega
    have e2 : j' + (h - 1 - b.2) + (a.2 + b.2) = (j' + a.2) + (h - 1) := by omega
    constructor
    · intro hc
      have hc' := (hv _ _).mp (List.cons.inj hc).2
      rw [← add_mod_cancel_iff Q _ _ (a.2 + b.2), e1, e2, add_mod_cancel_iff] at hc'
      exact hc'
    · intro hc
      have hc' : (j + (h - 1 - a.2)) % Q = (j' + (h - 1 - b.2)) % Q := by
        rw [← add_mod_cancel_iff Q _ _ (a.2 + b.2), e1, e2, add_mod_cancel_iff]
        exact hc
      show false :: v (j + (h - 1 - a.2)) = false :: v (j' + (h - 1 - b.2))
      rw [(hv _ _).mpr hc']
  have t2 : ipG eqB (A.map (fun a => (a.1, false :: v (j + (h - 1 - a.2)))))
      (B'.map (fun b => (b.1, true :: v (j' + κ + b.2)))) = 0 := by
    rw [ipG_map_map eqB (fun _ _ => false) (fun i => false :: v (j + (h - 1 - i)))
      (fun e => true :: v (j' + κ + e)) A B' (fun a _ b _ => by simp [eqB]), ipG_false]
  have t3 : ipG eqB (B.map (fun b => (b.1, true :: v (j + κ + b.2))))
      (A'.map (fun a => (a.1, false :: v (j' + (h - 1 - a.2))))) = 0 := by
    rw [ipG_map_map eqB (fun _ _ => false) (fun e => true :: v (j + κ + e))
      (fun i => false :: v (j' + (h - 1 - i))) B A' (fun a _ b _ => by simp [eqB]), ipG_false]
  have t4 : ipG eqB (B.map (fun b => (b.1, true :: v (j + κ + b.2))))
      (B'.map (fun b => (b.1, true :: v (j' + κ + b.2)))) = ipG (cong Q j j') B B' := by
    refine ipG_map_map eqB _ (fun e => true :: v (j + κ + e))
      (fun e => true :: v (j' + κ + e)) B B' (fun a _ b _ => ?_)
    unfold eqB cong
    apply decide_eq_decide.mpr
    have e1 : j + κ + a.2 = (j + a.2) + κ := by omega
    have e2 : j' + κ + b.2 = (j' + b.2) + κ := by omega
    constructor
    · intro hc
      have hc' := (hv _ _).mp (List.cons.inj hc).2
      rw [e1, e2, add_mod_cancel_iff] at hc'
      exact hc'
    · intro hc
      have hc' : (j + κ + a.2) % Q = (j' + κ + b.2) % Q := by
        rw [e1, e2, add_mod_cancel_iff]; exact hc
      show true :: v (j + κ + a.2) = true :: v (j' + κ + b.2)
      rw [(hv _ _).mpr hc']
  rw [t1, t2, t3, t4]
  omega

/-- Two columns of the same type are orthogonal: this is (W2). -/
theorem same_zero (Q h : Nat) (hhQ : h ≤ Q) (x y : List Int) (hx : x.length = h)
    (hy : y.length = h)
    (hW2 : ∀ t : Nat, 1 ≤ t →
      ipG (lag t) (wl x 0) (wl x 0) + ipG (lag t) (wl y 0) (wl y 0) = 0)
    (j j' : Nat) (hj : j < Q) (hj' : j' < j) :
    ipG (cong Q j j') (wl x 0) (wl x 0) + ipG (cong Q j j') (wl y 0) (wl y 0) = 0 := by
  have key : ∀ z : List Int, z.length = h →
      ipG (cong Q j j') (wl z 0) (wl z 0)
        = ipG (lag (j - j')) (wl z 0) (wl z 0) + ipG (lag (Q - (j - j'))) (wl z 0) (wl z 0) := by
    intro z hz
    rw [ipG_swap (lag (Q - (j - j'))) (wl z 0) (wl z 0)]
    apply ipG_or
    intro a ha b hb
    have ha' := mem_wl z 0 a ha
    have hb' := mem_wl z 0 b hb
    simp only [cong, lag, decide_eq_true_eq]
    rw [mod_eq_small Q _ _ (by omega) (by omega)]
    omega
  rw [key x hx, key y hy]
  have h1 := hW2 (j - j') (by omega)
  have h2 := hW2 (Q - (j - j')) (by omega)
  omega

theorem same_zero' (Q h : Nat) (hhQ : h ≤ Q) (x y : List Int) (hx : x.length = h)
    (hy : y.length = h)
    (hW2 : ∀ t : Nat, 1 ≤ t →
      ipG (lag t) (wl x 0) (wl x 0) + ipG (lag t) (wl y 0) (wl y 0) = 0)
    (j j' : Nat) (hj : j < Q) (hj' : j' < Q) (hne : j ≠ j') :
    ipG (cong Q j j') (wl x 0) (wl x 0) + ipG (cong Q j j') (wl y 0) (wl y 0) = 0 := by
  by_cases hlt : j' < j
  · exact same_zero Q h hhQ x y hx hy hW2 j j' hj hlt
  · have hsw : ∀ z : List Int, ipG (cong Q j j') (wl z 0) (wl z 0)
        = ipG (cong Q j' j) (wl z 0) (wl z 0) := by
      intro z
      rw [ipG_swap (cong Q j' j)]
      exact ipG_congr _ _ _ _ (fun a _ b _ => cong_symm Q j j' a.2 b.2)
    rw [hsw x, hsw y]
    exact same_zero Q h hhQ x y hx hy hW2 j' j hj' (by omega)

/-! ## The digit map is injective -/

/-- `U` applied `n` times. -/
def iterU (U : List Bool → List Bool) : Nat → List Bool → List Bool
  | 0, ξ => ξ
  | n + 1, ξ => iterU U n (U ξ)

theorem len_iterU (d : Nat) (U : List Bool → List Bool)
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d) :
    ∀ (n : Nat) (ξ : List Bool), ξ.length = d → (iterU U n ξ).length = d
  | 0, _, h => h
  | n + 1, ξ, h => len_iterU d U hU n (U ξ) (hU ξ h)

theorem inj_iterU (d : Nat) (U : List Bool → List Bool)
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (hinj : ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ') :
    ∀ (n : Nat) (ξ ξ' : List Bool), ξ.length = d → ξ'.length = d →
      iterU U n ξ = iterU U n ξ' → ξ = ξ'
  | 0, _, _, _, _, h => h
  | n + 1, ξ, ξ', h1, h2, h =>
      hinj ξ ξ' h1 h2 (inj_iterU d U hU hinj n (U ξ) (U ξ') (hU ξ h1) (hU ξ' h2) h)

theorem adj_iterU (d : Nat) (v : Nat → List Bool) (U : List Bool → List Bool)
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = d → bdot (v (j + 1)) ξ = bdot (v j) (U ξ)) :
    ∀ (n i : Nat) (ξ : List Bool), ξ.length = d → bdot (v (n + i)) ξ = bdot (v i) (iterU U n ξ)
  | 0, i, ξ, _ => by simp [iterU]
  | n + 1, i, ξ, h => by
      have e : n + 1 + i = (n + i) + 1 := by omega
      rw [e, hadj (n + i) ξ h, adj_iterU d v U hU hadj n i (U ξ) (hU ξ h)]
      rfl

theorem bool_cancel : ∀ (a a' x x' y y' : Bool),
    xor a x = xor a' x' → xor a y = xor a' y' → xor y x = xor y' x' := by decide

theorem bool_cancel' : ∀ (a a' x : Bool), xor a x = xor a' x → a = a' := by decide

/-- The digits of the `j = 0` columns determine the run. -/
theorem digits_inj (h d : Nat) (hd : d + 1 = 2 * h)
    (v : Nat → List Bool) (κ : Nat)
    (R1 : ∀ j : Nat, (v j).length = d)
    (R2 : ∀ j : Nat, j < d → v j = unitv d j)
    (R4 : ∀ j : Nat, vxor (v (κ + 1 + j)) (v (κ + j)) = v (h + j))
    (δ δ' : Bool) (η η' : List Bool) (hη : η.length = d) (hη' : η'.length = d)
    (hF : ∀ f : Nat, f < h → bdot (v f) η = bdot (v f) η')
    (hT : ∀ e : Nat, e < h → xor δ (bdot (v (κ + e)) η) = xor δ' (bdot (v (κ + e)) η')) :
    η = η' ∧ δ = δ' := by
  have hηeq : η = η' := by
    apply ext_getD d η η' hη hη'
    intro i hi
    by_cases hih : i < h
    · have := hF i hih
      rw [R2 i hi, bdot_unitv d i η hi, bdot_unitv d i η' hi] at this
      exact this
    · have hie : i = h + (i - h) := by omega
      have h0 := hT (i - h) (by omega)
      have h1 := hT (i - h + 1) (by omega)
      have h2 := bool_cancel _ _ _ _ _ _ h0 h1
      have e : κ + (i - h + 1) = κ + 1 + (i - h) := by omega
      rw [e, ← bdot_vxor _ _ _ (by rw [R1, R1]), ← bdot_vxor _ _ _ (by rw [R1, R1]),
        R4 (i - h), ← hie, R2 i hi, bdot_unitv d i η hi, bdot_unitv d i η' hi] at h2
      exact h2
  subst hηeq
  exact ⟨rfl, bool_cancel' _ _ _ (hT 0 (by omega))⟩

theorem spec_inj (h d : Nat) (hd : d + 1 = 2 * h)
    (v : Nat → List Bool) (κ : Nat) (U : List Bool → List Bool)
    (R1 : ∀ j : Nat, (v j).length = d)
    (R2 : ∀ j : Nat, j < d → v j = unitv d j)
    (R4 : ∀ j : Nat, vxor (v (κ + 1 + j)) (v (κ + j)) = v (h + j))
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (hinj : ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ')
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = d → bdot (v (j + 1)) ξ = bdot (v j) (U ξ))
    (A B : List (Int × Nat)) (hA : ∀ i : Nat, i < h → ∃ w : Int, (w, i) ∈ A)
    (hB : ∀ e : Nat, e < h → ∃ w : Int, (w, e) ∈ B) (j : Nat) :
    ∀ x ∈ allBits (2 * h), ∀ x' ∈ allBits (2 * h),
      (spec v h κ A B j).map (fun a => bdot a.2 x) = (spec v h κ A B j).map (fun a => bdot a.2 x')
        → x = x' := by
  intro x hx x' hx' hmap
  have hxl := (mem_allBits _ _).mp hx
  have hxl' := (mem_allBits _ _).mp hx'
  have hall := List.map_inj_left.mp hmap
  cases x with
  | nil => simp at hxl; omega
  | cons δ ξ =>
    cases x' with
    | nil => simp at hxl'; omega
    | cons δ' ξ' =>
      have hξ : ξ.length = d := by simp at hxl; omega
      have hξ' : ξ'.length = d := by simp at hxl'; omega
      have hF : ∀ f : Nat, f < h → bdot (v f) (iterU U j ξ) = bdot (v f) (iterU U j ξ') := by
        intro f hf
        obtain ⟨w, hw⟩ := hA (h - 1 - f) (by omega)
        have hm : (w, false :: v (j + (h - 1 - (h - 1 - f)))) ∈ spec v h κ A B j :=
          List.mem_append_left _ (List.mem_map.mpr ⟨(w, h - 1 - f), hw, rfl⟩)
        have := hall _ hm
        have e : h - 1 - (h - 1 - f) = f := by omega
        simp only [bdot, e, Bool.false_and, Bool.false_xor] at this
        rw [adj_iterU d v U hU hadj j f ξ hξ, adj_iterU d v U hU hadj j f ξ' hξ'] at this
        exact this
      have hT : ∀ e : Nat, e < h → xor δ (bdot (v (κ + e)) (iterU U j ξ))
          = xor δ' (bdot (v (κ + e)) (iterU U j ξ')) := by
        intro e he
        obtain ⟨w, hw⟩ := hB e he
        have hm : (w, true :: v (j + κ + e)) ∈ spec v h κ A B j :=
          List.mem_append_right _ (List.mem_map.mpr ⟨(w, e), hw, rfl⟩)
        have := hall _ hm
        simp only [bdot, Bool.true_and, Nat.add_assoc] at this
        rw [adj_iterU d v U hU hadj j (κ + e) ξ hξ, adj_iterU d v U hU hadj j (κ + e) ξ' hξ']
          at this
        exact this
      have := digits_inj h d hd v κ R1 R2 R4 δ δ' _ _ (len_iterU d U hU j ξ hξ)
        (len_iterU d U hU j ξ' hξ') hF hT
      have hξeq := inj_iterU d U hU hinj j ξ ξ' hξ hξ' this.1
      rw [hξeq, this.2]

theorem spec_fun_len (d h κ : Nat) (v : Nat → List Bool) (R1 : ∀ j : Nat, (v j).length = d)
    (A B : List (Int × Nat)) (j : Nat) : ∀ a ∈ spec v h κ A B j, a.2.length = d + 1 := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simp [R1]
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simp [R1]

/-- The Latin property of a column of the rule. -/
theorem spec_latin (h d : Nat) (hd : d + 1 = 2 * h)
    (v : Nat → List Bool) (κ : Nat) (U : List Bool → List Bool)
    (R1 : ∀ j : Nat, (v j).length = d)
    (R2 : ∀ j : Nat, j < d → v j = unitv d j)
    (R4 : ∀ j : Nat, vxor (v (κ + 1 + j)) (v (κ + j)) = v (h + j))
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (hinj : ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ')
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = d → bdot (v (j + 1)) ξ = bdot (v j) (U ξ))
    (x y : List Int) (hx : x.length = h) (hy : y.length = h)
    (hW : ((x ++ y).map Int.natAbs).Perm (pows (2 * h))) (j : Nat) :
    ((allBits (2 * h)).map (colval (spec v h κ (wl x 0) (wl y 0) j))).Perm (levels (2 ^ (2 * h))) := by
  apply latin_core (2 * h) _
  · simp [spec, length_wl, hx, hy]; omega
  · have e : (spec v h κ (wl x 0) (wl y 0) j).map Prod.fst = x ++ y := by
      unfold spec
      rw [List.map_append, List.map_map, List.map_map]
      show (wl x 0).map Prod.fst ++ (wl y 0).map Prod.fst = x ++ y
      rw [map_fst_wl, map_fst_wl]
    rw [e]; exact hW
  · exact spec_inj h d hd v κ U R1 R2 R4 hU hinj hadj (wl x 0) (wl y 0)
      (fun i hi => mem_wl_pos x 0 i (by omega) (by omega))
      (fun e he => mem_wl_pos y 0 e (by omega) (by omega)) j

/-! ## The theorem -/

/-- The two columns of the rule for the index `j`. -/
def spec1 (v : Nat → List Bool) (h κ : Nat) (p q : List Int) (j : Nat) : List (Int × List Bool) :=
  spec v h κ (wl p 0) (wl (q.map (fun a => -a)) 0) j

def spec2 (v : Nat → List Bool) (h κ : Nat) (p q : List Int) (j : Nat) : List (Int × List Bool) :=
  spec v h κ (wl q 0) (wl p 0) j

/-- The `2 Q` columns of the rule: `spec1 0, ..., spec1 (Q-1), spec2 0, ..., spec2 (Q-1)`. -/
def ruleSpecs (v : Nat → List Bool) (h κ Q : Nat) (p q : List Int) :
    List (List (Int × List Bool)) :=
  (List.range Q).map (spec1 v h κ p q) ++ (List.range Q).map (spec2 v h κ p q)

theorem rule_core (h d Q : Nat) (hd : d + 1 = 2 * h) (hQ : Q + 1 = 2 ^ d)
    (p q : List Int) (hp : p.length = h) (hq : q.length = h)
    (hW1 : ((p ++ q).map Int.natAbs).Perm (pows (2 * h)))
    (hW2 : ∀ t : Nat, 1 ≤ t →
      ipG (lag t) (wl p 0) (wl p 0) + ipG (lag t) (wl q 0) (wl q 0) = 0)
    (v : Nat → List Bool) (κ : Nat) (U : List Bool → List Bool)
    (R1 : ∀ j : Nat, (v j).length = d)
    (R2 : ∀ j : Nat, j < d → v j = unitv d j)
    (R3 : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q)
    (R4 : ∀ j : Nat, vxor (v (κ + 1 + j)) (v (κ + j)) = v (h + j))
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (hinj : ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ')
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = d → bdot (v (j + 1)) ξ = bdot (v j) (U ξ)) :
    IsOLH (2 ^ (2 * h)) (2 * Q) (design (2 * h) (ruleSpecs v h κ Q p q)) := by
  -- `h ≤ Q`
  have hhQ : h ≤ Q := by
    have h1 : h < 2 ^ h := Nat.lt_two_pow_self
    have h2 : 2 ^ h ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hnq : (q.map (fun a => -a)).length = h := by simp [hq]
  have hlen : (ruleSpecs v h κ Q p q).length = 2 * Q := by simp [ruleSpecs]; omega
  have hget : ∀ (i : Nat) (hi : i < (ruleSpecs v h κ Q p q).length),
      (ruleSpecs v h κ Q p q)[i] = if i < Q then spec1 v h κ p q i else spec2 v h κ p q (i - Q) := by
    intro i hi
    simp only [ruleSpecs, List.getElem_append, List.length_map, List.length_range]
    split <;> simp
  have hmemp : ∀ a ∈ wl p 0, a.2 < h := fun a ha => by have := mem_wl p 0 a ha; omega
  have hmemq : ∀ a ∈ wl q 0, a.2 < h := fun a ha => by have := mem_wl q 0 a ha; omega
  -- inner products
  have hneg : ∀ (R : Nat → Nat → Bool),
      ipG R (wl (q.map (fun a => -a)) 0) (wl (q.map (fun a => -a)) 0) = ipG R (wl q 0) (wl q 0) := by
    intro R
    rw [wl_neg, ipG_scale_left, ipG_scale_right]
    omega
  have o11 : ∀ j j' : Nat, j < Q → j' < Q → j ≠ j' →
      ipG eqB (spec1 v h κ p q j) (spec1 v h κ p q j') = 0 := by
    intro j j' hj hj' hne
    unfold spec1
    rw [ip_spec Q h κ v R3 _ _ _ _ hmemp hmemp, hneg]
    exact same_zero' Q h hhQ p q hp hq hW2 j j' hj hj' hne
  have o22 : ∀ j j' : Nat, j < Q → j' < Q → j ≠ j' →
      ipG eqB (spec2 v h κ p q j) (spec2 v h κ p q j') = 0 := by
    intro j j' hj hj' hne
    unfold spec2
    rw [ip_spec Q h κ v R3 _ _ _ _ hmemq hmemq]
    exact same_zero' Q h hhQ q p hq hp (fun t ht => by have := hW2 t ht; omega) j j' hj hj' hne
  have o12 : ∀ j j' : Nat, ipG eqB (spec1 v h κ p q j) (spec2 v h κ p q j') = 0 := by
    intro j j'
    unfold spec1 spec2
    rw [ip_spec Q h κ v R3 _ _ _ _ hmemp hmemq, wl_neg, ipG_scale_left]
    omega
  have o21 : ∀ j j' : Nat, ipG eqB (spec2 v h κ p q j) (spec1 v h κ p q j') = 0 := by
    intro j j'
    unfold spec1 spec2
    rw [ip_spec Q h κ v R3 _ _ _ _ hmemq hmemp, wl_neg, ipG_scale_right]
    omega
  refine design_isOLH (2 * h) (2 * Q) _ hlen ?_ ?_ ?_
  · intro s hs a ha
    have := spec_fun_len d h κ v R1
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      rw [this _ _ j a ha]; omega
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      rw [this _ _ j a ha]; omega
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      refine spec_latin h d hd v κ U R1 R2 R4 hU hinj hadj p _ hp hnq ?_ j
      have e : (p ++ q.map (fun a => -a)).map Int.natAbs = (p ++ q).map Int.natAbs := by
        simp only [List.map_append, List.map_map]
        congr 1
        exact List.map_congr_left (fun a _ => by simp)
      rw [e]; exact hW1
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      refine spec_latin h d hd v κ U R1 R2 R4 hU hinj hadj q p hq hp ?_ j
      exact ((List.perm_append_comm).map _).trans hW1
  · intro i j hi hj hij
    rw [hget i hi, hget j hj]
    by_cases h1 : i < Q <;> by_cases h2 : j < Q
    · rw [if_pos h1, if_pos h2]; exact o11 i j h1 h2 hij
    · rw [if_pos h1, if_neg h2]; exact o12 _ _
    · rw [if_neg h1, if_pos h2]; exact o21 _ _
    · rw [if_neg h1, if_neg h2]; exact o22 _ _ (by omega) (by omega) (by omega)

/-- The design of the rule for the field data `D`: the runs are the `2^(2^k)` bit vectors of
length `2^k`, and the columns are `spec1 j`, `spec2 j` for `j < 2^(2^k - 1) - 1`, with the weights
`(p, q) = weights (k - 1)`. -/
def ruleDesign (k : Nat) (D : PrimData k) : List (List Int) :=
  design (2 ^ k) (ruleSpecs D.v (2 ^ (k - 1)) D.kappa (2 ^ (2 ^ k - 1) - 1)
    (weights (k - 1)).1 (weights (k - 1)).2)

/-- **The rule.**  For every `k ≥ 1` and all field data `D : PrimData k`, the design `ruleDesign k D`
is an orthogonal Latin hypercube with `2^(2^k)` runs and `2^(2^k) - 2` columns. -/
theorem ruleDesign_isOLH (k : Nat) (hk : 1 ≤ k) (D : PrimData k) :
    IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) (ruleDesign k D) := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r : Nat, k = r + 1 := ⟨k - 1, by omega⟩
    rw [Nat.pow_succ]; simp; omega
  have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have hd : (2 ^ k - 1) + 1 = 2 * 2 ^ (k - 1) := by omega
  have hQ : (2 ^ (2 ^ k - 1) - 1) + 1 = 2 ^ (2 ^ k - 1) := by
    have := Nat.two_pow_pos (2 ^ k - 1); omega
  have hw := weights_length (k - 1)
  have h1 := weights_abs (k - 1)
  have e0 : 2 ^ (k - 1 + 1) = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ]; omega
  rw [e0] at h1
  have hrows := rule_core (2 ^ (k - 1)) (2 ^ k - 1) (2 ^ (2 ^ k - 1) - 1) hd hQ
    (weights (k - 1)).1 (weights (k - 1)).2 hw.1 hw.2 h1 (weights_corr (k - 1))
    D.v D.kappa D.U D.len_v D.unit_v D.v_eq_iff D.rec_v D.len_U D.inj_U D.adj_U
  have e2 : 2 * (2 ^ (2 ^ k - 1) - 1) = 2 ^ (2 ^ k) - 2 := by
    have e3 : 2 ^ (2 ^ k) = 2 ^ (2 ^ k - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    omega
  rw [← hpow, e2] at hrows
  exact hrows

/-- **Existence form.**  For every `k ≥ 1` (in particular every `k ≥ 2`) and all field data
`D : PrimData k` there is an orthogonal Latin hypercube with `2^(2^k)` runs and `2^(2^k) - 2`
columns. -/
theorem rule_general (k : Nat) (hk : 1 ≤ k) (D : PrimData k) :
    ∃ rows : List (List Int), IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) rows :=
  ⟨ruleDesign k D, ruleDesign_isOLH k hk D⟩

end OLH
