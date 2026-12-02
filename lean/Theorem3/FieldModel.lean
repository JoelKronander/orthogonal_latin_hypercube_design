import Theorem1.Saturated
import Theorem3.Rule

/-!
# Field data from an abstract model of the field with `2^d` elements

`Theorem3/Rule.lean` proves the rule from field data `PrimData k` (hypotheses R1-R5).  This file reduces
the existence of such data to a short list of properties of a "model" (`primData_of_field`), with
`d = 2^k - 1` and `Q = 2^d - 1`:

* a type `K` with a binary operation `add`, an element `zero` with `add zero zero = zero`,
  a map `mulg : K → K` (multiplication by the primitive element) and a sequence `pw : Nat → K`
  (the powers of the primitive element) with `mulg (pw j) = pw (j + 1)`, `mulg` additive;
* coordinate functions `co i : K → Bool` (`i < d`), additive, jointly injective, with
  `co i (pw j) = [i = j]` for `i, j < d` (so `pw 0, ..., pw (d-1)` is the basis of the coordinates);
* `pw a = pw b ↔ a % Q = b % Q`;
* one relation `add (pw (m + 1)) (pw m) = pw 0`.

Nothing else about `K` is used: no associativity, no commutativity, no field axioms.  From this,
`primData_of_field` constructs `PrimData k` with

* `v j` = the coordinate vector of `pw j`,
* `kappa = m + 2^(k-1)`,
* `U ξ` = the list of the values `<v (i + 1), ξ>`, `i < d`.

(R5) needs that every element is the sum of the `pw l` selected by its coordinates; this is proved
here from the injectivity of the coordinates (`Prim.lin_cv`).  The injectivity of `U` is not a
hypothesis: it follows from the periodicity `v (Q + i) = v i` (`Prim.inj_of_period`).

The file ends with the consequences of `Nonempty (PrimData k)` that do not mention the data:
`rule_of_field`, `no_saturated_two_pow`, `kstar_of_field`.

Core Lean only.  The only user of this file is `Theorem3/Field.lean`, which
supplies the model from a finite field and so proves `Nonempty (PrimData k)` for every `k ≥ 2`.
-/
namespace OLH

universe u

namespace Prim

/-! ## Tabulated lists -/

/-- The list `[f s, f (s + 1), ..., f (s + n - 1)]`. -/
def tab (f : Nat → Bool) : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, s => f s :: tab f n (s + 1)

theorem length_tab (f : Nat → Bool) : ∀ (n s : Nat), (tab f n s).length = n
  | 0, _ => rfl
  | n + 1, s => by simp [tab, length_tab f n (s + 1)]

theorem getD_tab (f : Nat → Bool) : ∀ (n s i : Nat), i < n → (tab f n s).getD i false = f (s + i)
  | 0, _, i, h => by omega
  | n + 1, s, 0, _ => by simp [tab]
  | n + 1, s, i + 1, h => by
      have ih := getD_tab f n (s + 1) i (by omega)
      have e : s + 1 + i = s + (i + 1) := by omega
      rw [e] at ih
      simpa [tab] using ih

theorem tab_congr (f g : Nat → Bool) : ∀ (n s : Nat),
    (∀ i : Nat, s ≤ i → i < s + n → f i = g i) → tab f n s = tab g n s
  | 0, _, _ => rfl
  | n + 1, s, h => by
      simp only [tab]
      rw [h s (by omega) (by omega), tab_congr f g n (s + 1) (fun i h1 h2 => h i (by omega) (by omega))]

theorem tab_xor (f g : Nat → Bool) : ∀ (n s : Nat),
    tab (fun i => xor (f i) (g i)) n s = vxor (tab f n s) (tab g n s)
  | 0, _ => rfl
  | n + 1, s => by
      simp only [tab, vxor]
      rw [tab_xor f g n (s + 1)]

theorem length_unitv : ∀ (d j : Nat), (unitv d j).length = d
  | 0, _ => rfl
  | d + 1, 0 => by simp [unitv]
  | d + 1, j + 1 => by simp [unitv, length_unitv d j]

theorem getD_zeros : ∀ (d i : Nat), (List.replicate d false).getD i false = false
  | 0, _ => by simp
  | d + 1, 0 => by simp [List.replicate_succ]
  | d + 1, i + 1 => by
      have ih := getD_zeros d i
      simpa [List.replicate_succ] using ih

theorem getD_unitv : ∀ (d j i : Nat), j < d → (unitv d j).getD i false = decide (i = j)
  | 0, _, _, h => by omega
  | d + 1, 0, 0, _ => by simp [unitv]
  | d + 1, 0, i + 1, _ => by
      have h0 := getD_zeros d i
      simpa [unitv] using h0
  | d + 1, j + 1, 0, _ => by simp [unitv]
  | d + 1, j + 1, i + 1, h => by
      have ih := getD_unitv d j i (by omega)
      simpa [unitv] using ih

theorem xor4 : ∀ a b c e : Bool, xor (xor a b) (xor c e) = xor (xor a c) (xor b e) := by decide

theorem eq_of_xor_false : ∀ a b : Bool, xor a b = false → a = b := by decide

/-! ## Coordinate vectors -/

/-- The coordinate vector `[co 0 y, ..., co (d-1) y]` of `y`. -/
def cv {K : Type u} (co : Nat → K → Bool) (d : Nat) (y : K) : List Bool :=
  tab (fun i => co i y) d 0

theorem length_cv {K : Type u} (co : Nat → K → Bool) (d : Nat) (y : K) : (cv co d y).length = d :=
  length_tab _ d 0

theorem getD_cv {K : Type u} (co : Nat → K → Bool) (d : Nat) (y : K) (i : Nat) (hi : i < d) :
    (cv co d y).getD i false = co i y := by
  have h := getD_tab (fun i => co i y) d 0 i hi
  rw [Nat.zero_add] at h
  exact h

theorem cv_add {K : Type u} (add : K → K → K) (co : Nat → K → Bool) (d : Nat)
    (co_add : ∀ (i : Nat) (x y : K), i < d → co i (add x y) = xor (co i x) (co i y)) (x y : K) :
    cv co d (add x y) = vxor (cv co d x) (cv co d y) := by
  unfold cv
  rw [← tab_xor]
  exact tab_congr _ _ d 0 (fun i _ hi => co_add i x y (by omega))

theorem cv_pw {K : Type u} (pw : Nat → K) (co : Nat → K → Bool) (d : Nat)
    (co_pw : ∀ i j : Nat, i < d → j < d → co i (pw j) = decide (i = j)) (j : Nat) (hj : j < d) :
    cv co d (pw j) = unitv d j :=
  ext_getD d _ _ (length_cv co d (pw j)) (length_unitv d j) (fun i hi => by
    rw [getD_cv co d (pw j) i hi, getD_unitv d j i hj, co_pw i j hi hj])

theorem cv_inj {K : Type u} (co : Nat → K → Bool) (d : Nat)
    (co_inj : ∀ x y : K, (∀ i : Nat, i < d → co i x = co i y) → x = y) (x y : K)
    (h : cv co d x = cv co d y) : x = y :=
  co_inj x y (fun i hi => by rw [← getD_cv co d x i hi, ← getD_cv co d y i hi, h])

/-! ## Every element is the sum of the basis elements selected by its coordinates -/

/-- `Σ_l c_l pw (s + l)`, for `c = [c_0, c_1, ...]`. -/
def lin {K : Type u} (zero : K) (add : K → K → K) (pw : Nat → K) : List Bool → Nat → K
  | [], _ => zero
  | c :: cs, s => add (if c then pw s else zero) (lin zero add pw cs (s + 1))

/-- `Σ_l c_l φ (pw (s + l))` in `F_2`. -/
def ev {K : Type u} (pw : Nat → K) (φ : K → Bool) : List Bool → Nat → Bool
  | [], _ => false
  | c :: cs, s => xor (c && φ (pw s)) (ev pw φ cs (s + 1))

theorem phi_zero {K : Type u} (zero : K) (add : K → K → K) (hz : add zero zero = zero)
    (φ : K → Bool) (hφ : ∀ x y : K, φ (add x y) = xor (φ x) (φ y)) : φ zero = false := by
  have h := hφ zero zero
  rw [hz] at h
  revert h
  cases φ zero <;> simp

/-- An additive functional applied to a sum. -/
theorem phi_lin {K : Type u} (zero : K) (add : K → K → K) (pw : Nat → K)
    (hz : add zero zero = zero) (φ : K → Bool) (hφ : ∀ x y : K, φ (add x y) = xor (φ x) (φ y)) :
    ∀ (cs : List Bool) (s : Nat), φ (lin zero add pw cs s) = ev pw φ cs s
  | [], _ => phi_zero zero add hz φ hφ
  | c :: cs, s => by
      simp only [lin, ev]
      rw [hφ, phi_lin zero add pw hz φ hφ cs (s + 1)]
      cases c
      · simp [phi_zero zero add hz φ hφ]
      · simp

theorem ev_zero {K : Type u} (pw : Nat → K) (φ : K → Bool) (d : Nat)
    (h0 : ∀ l : Nat, l < d → φ (pw l) = false) :
    ∀ (cs : List Bool) (s : Nat), s + cs.length ≤ d → ev pw φ cs s = false
  | [], _, _ => rfl
  | c :: cs, s, h => by
      simp only [List.length_cons] at h
      simp only [ev]
      rw [h0 s (by omega), ev_zero pw φ d h0 cs (s + 1) (by omega)]
      simp

/-- If `ψ` is the `i`-th coordinate, the sum picks the entry number `i`. -/
theorem ev_coord {K : Type u} (pw : Nat → K) (ψ : K → Bool) (d i : Nat)
    (h : ∀ l : Nat, l < d → ψ (pw l) = decide (i = l)) :
    ∀ (cs : List Bool) (s : Nat), s + cs.length ≤ d →
      ev pw ψ cs s = (if s ≤ i then cs.getD (i - s) false else false)
  | [], s, _ => by simp [ev]
  | c :: cs, s, hl => by
      simp only [List.length_cons] at hl
      simp only [ev]
      rw [h s (by omega), ev_coord pw ψ d i h cs (s + 1) (by omega)]
      by_cases h1 : i = s
      · subst h1
        rw [ite_eq_right (by omega), ite_eq_left (Nat.le_refl _), Nat.sub_self]
        simp
      · by_cases h2 : s < i
        · obtain ⟨t, rfl⟩ : ∃ t : Nat, i = s + 1 + t := ⟨i - (s + 1), by omega⟩
          have e1 : s + 1 + t - (s + 1) = t := by omega
          have e2 : s + 1 + t - s = t + 1 := by omega
          rw [ite_eq_left (by omega), ite_eq_left (by omega), e1, e2]
          simp [h1]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp [h1]

/-- Every element is the sum of the `pw l`, `l < d`, selected by its coordinates. -/
theorem lin_cv {K : Type u} (zero : K) (add : K → K → K) (pw : Nat → K) (co : Nat → K → Bool)
    (d : Nat) (hz : add zero zero = zero)
    (co_add : ∀ (i : Nat) (x y : K), i < d → co i (add x y) = xor (co i x) (co i y))
    (co_pw : ∀ i j : Nat, i < d → j < d → co i (pw j) = decide (i = j))
    (co_inj : ∀ x y : K, (∀ i : Nat, i < d → co i x = co i y) → x = y) (y : K) :
    lin zero add pw (cv co d y) 0 = y := by
  apply co_inj
  intro i hi
  rw [phi_lin zero add pw hz (co i) (fun x y => co_add i x y hi) (cv co d y) 0,
    ev_coord pw (co i) d i (fun l hl => co_pw i l hi hl) (cv co d y) 0
      (by rw [length_cv]; omega),
    ite_eq_left (Nat.zero_le _), Nat.sub_zero, getD_cv co d y i hi]

/-- An additive functional that vanishes on `pw 0, ..., pw (d-1)` vanishes everywhere. -/
theorem additive_zero {K : Type u} (zero : K) (add : K → K → K) (pw : Nat → K)
    (co : Nat → K → Bool) (d : Nat) (hz : add zero zero = zero)
    (co_add : ∀ (i : Nat) (x y : K), i < d → co i (add x y) = xor (co i x) (co i y))
    (co_pw : ∀ i j : Nat, i < d → j < d → co i (pw j) = decide (i = j))
    (co_inj : ∀ x y : K, (∀ i : Nat, i < d → co i x = co i y) → x = y)
    (φ : K → Bool) (hφ : ∀ x y : K, φ (add x y) = xor (φ x) (φ y))
    (h0 : ∀ l : Nat, l < d → φ (pw l) = false) (y : K) : φ y = false := by
  have h := phi_lin zero add pw hz φ hφ (cv co d y) 0
  rw [lin_cv zero add pw co d hz co_add co_pw co_inj y] at h
  rw [h]
  exact ev_zero pw φ d h0 (cv co d y) 0 (by rw [length_cv]; omega)

/-! ## (R5): the transpose of the multiplication by the primitive element -/

/-- `U ξ = [<v 1, ξ>, ..., <v d, ξ>]`, where `v j` is the coordinate vector of `pw j`. -/
def Umap {K : Type u} (pw : Nat → K) (co : Nat → K → Bool) (d : Nat) (ξ : List Bool) : List Bool :=
  tab (fun i => bdot (cv co d (pw (i + 1))) ξ) d 0

theorem length_Umap {K : Type u} (pw : Nat → K) (co : Nat → K → Bool) (d : Nat) (ξ : List Bool) :
    (Umap pw co d ξ).length = d :=
  length_tab _ d 0

theorem adj_Umap {K : Type u} (zero : K) (add : K → K → K) (mulg : K → K) (pw : Nat → K)
    (co : Nat → K → Bool) (d : Nat) (hz : add zero zero = zero)
    (mulg_add : ∀ x y : K, mulg (add x y) = add (mulg x) (mulg y))
    (mulg_pw : ∀ j : Nat, mulg (pw j) = pw (j + 1))
    (co_add : ∀ (i : Nat) (x y : K), i < d → co i (add x y) = xor (co i x) (co i y))
    (co_pw : ∀ i j : Nat, i < d → j < d → co i (pw j) = decide (i = j))
    (co_inj : ∀ x y : K, (∀ i : Nat, i < d → co i x = co i y) → x = y)
    (j : Nat) (ξ : List Bool) :
    bdot (cv co d (pw (j + 1))) ξ = bdot (cv co d (pw j)) (Umap pw co d ξ) := by
  have key := additive_zero zero add pw co d hz co_add co_pw co_inj
    (fun y => xor (bdot (cv co d (mulg y)) ξ) (bdot (cv co d y) (Umap pw co d ξ)))
    (fun x y => by
      show xor (bdot (cv co d (mulg (add x y))) ξ) (bdot (cv co d (add x y)) (Umap pw co d ξ))
        = xor (xor (bdot (cv co d (mulg x)) ξ) (bdot (cv co d x) (Umap pw co d ξ)))
            (xor (bdot (cv co d (mulg y)) ξ) (bdot (cv co d y) (Umap pw co d ξ)))
      rw [mulg_add, cv_add add co d co_add, cv_add add co d co_add,
        bdot_vxor _ _ _ (by rw [length_cv, length_cv]),
        bdot_vxor _ _ _ (by rw [length_cv, length_cv])]
      exact xor4 _ _ _ _)
    (fun l hl => by
      show xor (bdot (cv co d (mulg (pw l))) ξ) (bdot (cv co d (pw l)) (Umap pw co d ξ)) = false
      have e : (Umap pw co d ξ).getD l false = bdot (cv co d (pw (l + 1))) ξ := by
        have h := getD_tab (fun i => bdot (cv co d (pw (i + 1))) ξ) d 0 l hl
        rw [Nat.zero_add] at h
        exact h
      rw [mulg_pw, cv_pw pw co d co_pw l hl, bdot_unitv d l _ hl, e]
      simp)
    (pw j)
  have key' : xor (bdot (cv co d (mulg (pw j))) ξ) (bdot (cv co d (pw j)) (Umap pw co d ξ))
      = false := key
  rw [mulg_pw] at key'
  exact eq_of_xor_false _ _ key'

/-- Injectivity of `U` from the periodicity of `v`: `U^Q` is the identity on vectors of length
`d`, because `<v i, U^Q ξ> = <v (Q + i), ξ> = <v i, ξ>` and `v i` is the `i`-th unit vector. -/
theorem inj_of_period (d Q : Nat) (hQ : 0 < Q) (v : Nat → List Bool) (U : List Bool → List Bool)
    (unit_v : ∀ j : Nat, j < d → v j = unitv d j)
    (per : ∀ i : Nat, v (Q + i) = v i)
    (len_U : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (adj_U : ∀ (j : Nat) (ξ : List Bool), ξ.length = d → bdot (v (j + 1)) ξ = bdot (v j) (U ξ)) :
    ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ' := by
  have fix : ∀ ξ : List Bool, ξ.length = d → iterU U Q ξ = ξ := by
    intro ξ hξ
    apply ext_getD d _ _ (len_iterU d U len_U Q ξ hξ) hξ
    intro i hi
    rw [← bdot_unitv d i (iterU U Q ξ) hi, ← bdot_unitv d i ξ hi, ← unit_v i hi,
      ← adj_iterU d v U len_U adj_U Q i ξ hξ, per i]
  intro ξ ξ' h1 h2 e
  obtain ⟨Q', rfl⟩ : ∃ Q' : Nat, Q = Q' + 1 := ⟨Q - 1, by omega⟩
  have a1 := fix ξ h1
  have a2 := fix ξ' h2
  have a3 : iterU U (Q' + 1) ξ = iterU U (Q' + 1) ξ' := by
    show iterU U Q' (U ξ) = iterU U Q' (U ξ')
    rw [e]
  rw [a1, a2] at a3
  exact a3

/-! ## (R4) -/

/-- The relation `pw (m + 1) + pw m = pw 0`, multiplied by `pw t`. -/
theorem shift_rel {K : Type u} (add : K → K → K) (mulg : K → K) (pw : Nat → K)
    (mulg_add : ∀ x y : K, mulg (add x y) = add (mulg x) (mulg y))
    (mulg_pw : ∀ j : Nat, mulg (pw j) = pw (j + 1)) (m : Nat)
    (h1 : add (pw (m + 1)) (pw m) = pw 0) :
    ∀ t : Nat, add (pw (m + 1 + t)) (pw (m + t)) = pw t
  | 0 => h1
  | t + 1 => by
      have ih := congrArg mulg (shift_rel add mulg pw mulg_add mulg_pw m h1 t)
      rw [mulg_add, mulg_pw, mulg_pw, mulg_pw] at ih
      exact ih

/-! ## Arithmetic -/

/-- For `k ≥ 2`: `d = 2^k - 1 ≥ 3` and `Q = 2^d - 1 ≥ 7`. -/
theorem arith (k : Nat) (hk : 2 ≤ k) (d Q : Nat) (hd : d = 2 ^ k - 1) (hQ : Q = 2 ^ d - 1) :
    3 ≤ d ∧ 7 ≤ Q := by
  have h1 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have e1 : 2 ^ 2 = 4 := rfl
  have hd3 : 3 ≤ d := by omega
  have h2 : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd3
  have e2 : 2 ^ 3 = 8 := rfl
  exact ⟨hd3, by omega⟩

end Prim

/-! ## The field data -/

/-- **Field data from a model.**  `d = 2^k - 1`, `Q = 2^d - 1` (they are separate arguments, with
the two equations as hypotheses, so that a user of this theorem never has to rewrite inside a power).
See the header of the file for the meaning of the other hypotheses. -/
theorem primData_of_field (k : Nat) (hk : 1 ≤ k) (d Q : Nat) (hd : d = 2 ^ k - 1)
    (hQ : Q = 2 ^ d - 1) {K : Type u} (zero : K) (add : K → K → K)
    (mulg : K → K) (pw : Nat → K) (co : Nat → K → Bool) (m : Nat)
    (add_zero : add zero zero = zero)
    (mulg_add : ∀ x y : K, mulg (add x y) = add (mulg x) (mulg y))
    (mulg_pw : ∀ j : Nat, mulg (pw j) = pw (j + 1))
    (co_add : ∀ (i : Nat) (x y : K), i < d → co i (add x y) = xor (co i x) (co i y))
    (co_pw : ∀ i j : Nat, i < d → j < d → co i (pw j) = decide (i = j))
    (co_inj : ∀ x y : K, (∀ i : Nat, i < d → co i x = co i y) → x = y)
    (pw_eq : ∀ a b : Nat, pw a = pw b ↔ a % Q = b % Q)
    (one_rel : add (pw (m + 1)) (pw m) = pw 0) :
    Nonempty (PrimData k) := by
  subst hd
  subst hQ
  have hk2 : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) hk; simpa using this
  have hQ : 0 < 2 ^ (2 ^ k - 1) - 1 := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ 2 ^ k - 1 by omega)
    have e : 2 ^ 1 = 2 := rfl
    omega
  have hv_eq : ∀ a b : Nat, Prim.cv co (2 ^ k - 1) (pw a) = Prim.cv co (2 ^ k - 1) (pw b)
      ↔ a % (2 ^ (2 ^ k - 1) - 1) = b % (2 ^ (2 ^ k - 1) - 1) := by
    intro a b
    constructor
    · intro h
      exact (pw_eq a b).mp (Prim.cv_inj co (2 ^ k - 1) co_inj _ _ h)
    · intro h
      rw [(pw_eq a b).mpr h]
  have hunit : ∀ j : Nat, j < 2 ^ k - 1 →
      Prim.cv co (2 ^ k - 1) (pw j) = unitv (2 ^ k - 1) j :=
    fun j hj => Prim.cv_pw pw co (2 ^ k - 1) co_pw j hj
  have hlenU : ∀ ξ : List Bool, ξ.length = 2 ^ k - 1 →
      (Prim.Umap pw co (2 ^ k - 1) ξ).length = 2 ^ k - 1 :=
    fun ξ _ => Prim.length_Umap pw co (2 ^ k - 1) ξ
  have hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = 2 ^ k - 1 →
      bdot (Prim.cv co (2 ^ k - 1) (pw (j + 1))) ξ
        = bdot (Prim.cv co (2 ^ k - 1) (pw j)) (Prim.Umap pw co (2 ^ k - 1) ξ) :=
    fun j ξ _ => Prim.adj_Umap zero add mulg pw co (2 ^ k - 1) add_zero mulg_add mulg_pw
      co_add co_pw co_inj j ξ
  exact ⟨{
    v := fun j => Prim.cv co (2 ^ k - 1) (pw j)
    kappa := m + 2 ^ (k - 1)
    U := Prim.Umap pw co (2 ^ k - 1)
    len_v := fun j => Prim.length_cv co (2 ^ k - 1) (pw j)
    unit_v := hunit
    v_eq_iff := hv_eq
    rec_v := by
      intro j
      have h := Prim.shift_rel add mulg pw mulg_add mulg_pw m one_rel (2 ^ (k - 1) + j)
      have e1 : m + 1 + (2 ^ (k - 1) + j) = m + 2 ^ (k - 1) + 1 + j := by omega
      have e2 : m + (2 ^ (k - 1) + j) = m + 2 ^ (k - 1) + j := by omega
      rw [e1, e2] at h
      show vxor (Prim.cv co (2 ^ k - 1) (pw (m + 2 ^ (k - 1) + 1 + j)))
          (Prim.cv co (2 ^ k - 1) (pw (m + 2 ^ (k - 1) + j)))
        = Prim.cv co (2 ^ k - 1) (pw (2 ^ (k - 1) + j))
      rw [← Prim.cv_add add co (2 ^ k - 1) co_add, h]
    len_U := hlenU
    inj_U := Prim.inj_of_period (2 ^ k - 1) (2 ^ (2 ^ k - 1) - 1) hQ
      (fun j => Prim.cv co (2 ^ k - 1) (pw j)) (Prim.Umap pw co (2 ^ k - 1)) hunit
      (fun i => (hv_eq _ _).mpr (Nat.add_mod_left _ _)) hlenU hadj
    adj_U := hadj }⟩

/-- The rule as a statement that does not mention the field data: if field data exist for `k`,
there is an orthogonal Latin hypercube with `2^(2^k)` runs and `2^(2^k) - 2` columns. -/
theorem rule_of_field (k : Nat) (hk : 1 ≤ k) (h : Nonempty (PrimData k)) :
    ∃ rows : List (List Int), IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) rows :=
  h.elim (fun D => rule_general k hk D)

/-- With `2^(2^k)` runs, `k ≥ 1`, there is no orthogonal Latin hypercube with `2^(2^k) - 1`
columns (`4` divides `2^(2^k)`). -/
theorem no_saturated_two_pow (k : Nat) (hk : 1 ≤ k) :
    ¬ ∃ D : List (List Int), IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 1) D := by
  rintro ⟨D, hD⟩
  have hk2 : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) hk; simpa using this
  obtain ⟨r, hr⟩ : ∃ r : Nat, 2 ^ k = r + 2 := ⟨2 ^ k - 2, by omega⟩
  have h4 : 2 ^ (2 ^ k) % 4 = 0 := by
    rw [hr, Nat.pow_add]
    exact Nat.mul_mod_left _ _
  exact no_saturated_of_four_dvd (2 ^ (2 ^ k)) (Nat.two_pow_pos _) h4 D hD

/-- If field data exist for `k`, then with `n = 2^(2^k)` runs `n - 2` columns are possible and
`n - 1` are not. -/
theorem kstar_of_field (k : Nat) (hk : 1 ≤ k) (h : Nonempty (PrimData k)) :
    (∃ D : List (List Int), IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) D)
      ∧ ¬ ∃ D : List (List Int), IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 1) D :=
  ⟨rule_of_field k hk h, no_saturated_two_pow k hk⟩

end OLH
