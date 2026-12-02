import Theorem3.Rule

/-!
# Proposition 5: four blocks of weighted sequences give `2^m − 4` columns for `2^m` runs

Notation: `m = r + 2` factors, `n = 2^m` runs, `Q = 2^r − 1`.  The runs are the bit vectors `δ ++ ξ`
with `δ` of length 2 and `ξ` of length `r`.  The contrasts that the columns use are `h ++ v e`, where
`h` is one of the four vectors of length 2 (the block) and `v e` is the vector of `τ^e` in the basis
`1, τ, …, τ^(r−1)` of the field with `2^r` elements.

* `sv c`: the powers of `τ`, by a shift register.  `c` holds the coefficients of
  `τ^r = Σ c_i τ^i`.  `sU c` is the transpose of the multiplication by `τ`.
* A `Row` is one row of the 4 × 4 array of the paper: for each of the four blocks, a list of terms
  (weight, exponent).  The shift `κ_b` of the block is added to the exponents.
* `specOf v R j`: the column of the row `R` and the turn `j`: the sum of
  `weight · χ(h_b ++ v (j + exponent))` over the terms of the four blocks.
* `array_isOLH`: the columns `specOf (sv c) R j`, for `R` in `rows` and `j < Q`, form an orthogonal
  Latin hypercube with `2^(r+2)` runs and `rows.length · Q` columns, if five conditions hold, each of
  which is a finite computation:
  - `sv c Q = sv c 0` and `noRet …`: `τ` has order exactly `Q`;
  - `rowOK`: in each row the weights are `±1, ±2, …, ±2^(m−1)`, each once, and the `m` contrasts of
    the column with turn 0 are linearly independent (no nonzero run is orthogonal to all of them);
  - `rowsOK`: the product of the array with its transpose is diagonal, for every turn.

The proof is the one of Theorem 3 (a).  Orthogonality: two contrasts are equal exactly when they
belong to the same block and their exponents are congruent modulo `Q`, so the inner product of two
columns is a coefficient of the product of the array with its transpose (`ip_specOf`).  Latin: by
Proposition 3 a column is a permutation of the levels when its contrasts are independent, and the
turn `j` only applies the invertible map `sU c` to the runs `j` times (`digits_turn`).

Core Lean only.
-/

namespace OLHArr

open OLH

/-! ## Bit vectors -/

theorem bdot_comm : ∀ (y x : List Bool), bdot y x = bdot x y
  | [], x => by rw [bdot_nil_left, bdot_nil_right]
  | _ :: _, [] => by rw [bdot_nil_left, bdot_nil_right]
  | a :: y, b :: x => by simp [bdot, bdot_comm y x, Bool.and_comm]

theorem bdot_append : ∀ (h δ y ξ : List Bool), h.length = δ.length →
    bdot (h ++ y) (δ ++ ξ) = xor (bdot h δ) (bdot y ξ)
  | [], [], y, ξ, _ => by simp [bdot_nil_left]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: h, b :: δ, y, ξ, hl => by
      simp only [List.cons_append, bdot, bdot_append h δ y ξ (by simpa using hl)]
      cases (a && b) <;> cases bdot h δ <;> cases bdot y ξ <;> rfl

theorem length_vxor : ∀ (a b : List Bool), a.length = b.length → (vxor a b).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: a, _ :: b, h => by simp [vxor, length_vxor a b (by simpa using h)]

theorem eq_of_vxor_zeros : ∀ (a b : List Bool), a.length = b.length →
    vxor a b = List.replicate a.length false → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, e => by
      simp only [vxor, List.length_cons, List.replicate_succ, List.cons.injEq] at e
      have := eq_of_vxor_zeros a b (by simpa using h) e.2
      subst this
      have e1 := e.1
      cases x <;> cases y <;> simp_all

theorem len_unitv : ∀ (d j : Nat), (unitv d j).length = d
  | 0, _ => rfl
  | d + 1, 0 => by simp [unitv]
  | d + 1, j + 1 => by simp [unitv, len_unitv d j]

/-- The last entry (`false` for the empty list). -/
def lastB : List Bool → Bool
  | [] => false
  | [a] => a
  | _ :: b :: y => lastB (b :: y)

/-- All entries but the last. -/
def initB : List Bool → List Bool
  | [] => []
  | [_] => []
  | a :: b :: y => a :: initB (b :: y)

theorem init_last : ∀ y : List Bool, y ≠ [] → initB y ++ [lastB y] = y
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: y, _ => by
      simp only [initB, lastB, List.cons_append]
      rw [init_last (b :: y) (by simp)]

theorem len_initB : ∀ y : List Bool, (initB y).length = y.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: y => by
      simp only [initB, List.length_cons, len_initB (b :: y)]
      omega

/-! ## The shift register -/

/-- Multiplication by `τ` in the basis `1, τ, …, τ^(r−1)`, where `τ^r = Σ c_i τ^i`. -/
def sstep (c y : List Bool) : List Bool :=
  vxor (false :: initB y) (if lastB y then c else List.replicate c.length false)

/-- The transpose of the multiplication by `τ`. -/
def sU (c ξ : List Bool) : List Bool := ξ.tail ++ [bdot c ξ]

/-- The vector of `τ^j`. -/
def sv (c : List Bool) : Nat → List Bool
  | 0 => unitv c.length 0
  | j + 1 => sstep c (sv c j)

theorem len_sstep (c y : List Bool) (hy : y.length = c.length) (hc : 0 < c.length) :
    (sstep c y).length = c.length := by
  unfold sstep
  have h1 : (false :: initB y).length = c.length := by
    simp only [List.length_cons, len_initB]
    omega
  split
  · rw [length_vxor _ _ h1, h1]
  · rw [length_vxor _ _ (by simp [h1]), h1]

theorem len_sv (c : List Bool) (hc : 0 < c.length) : ∀ j : Nat, (sv c j).length = c.length
  | 0 => len_unitv _ _
  | j + 1 => len_sstep c (sv c j) (len_sv c hc j) hc

theorem len_sU (c ξ : List Bool) (hξ : ξ.length = c.length) (hc : 0 < c.length) :
    (sU c ξ).length = c.length := by
  unfold sU
  simp only [List.length_append, List.length_tail, List.length_cons, List.length_nil]
  omega

theorem adj_sstep (c y ξ : List Bool) (hy : y.length = c.length) (hξ : ξ.length = c.length)
    (hc : 0 < c.length) : bdot (sstep c y) ξ = bdot y (sU c ξ) := by
  have hy0 : y ≠ [] := by
    intro h
    rw [h] at hy
    simp at hy
    omega
  cases ξ with
  | nil => simp at hξ; omega
  | cons x0 ξ' =>
    have hi : (initB y).length = ξ'.length := by
      rw [len_initB]
      simp only [List.length_cons] at hξ
      omega
    have e1 : bdot (sstep c y) (x0 :: ξ') = xor (bdot (initB y) ξ') (lastB y && bdot c (x0 :: ξ')) := by
      unfold sstep
      rw [bdot_vxor]
      · have h2 : bdot (false :: initB y) (x0 :: ξ') = bdot (initB y) ξ' := by simp [bdot]
        rw [h2]
        cases hl : lastB y <;> simp [bdot_zeros]
      · simp only [List.length_cons, len_initB]
        split
        · omega
        · rw [List.length_replicate]
          omega
    have e2 : bdot y (sU c (x0 :: ξ')) = xor (bdot (initB y) ξ') (lastB y && bdot c (x0 :: ξ')) := by
      unfold sU
      conv => lhs; rw [← init_last y hy0]
      rw [List.tail_cons, bdot_append _ _ _ _ hi]
      simp [bdot]
    rw [e1, e2]

theorem inj_sU (c ξ ξ' : List Bool) (hc0 : c.headD false = true) (hξ : ξ.length = c.length)
    (hξ' : ξ'.length = c.length) (h : sU c ξ = sU c ξ') : ξ = ξ' := by
  cases c with
  | nil => simp at hc0
  | cons c0 c' =>
    simp only [List.headD_cons] at hc0
    subst hc0
    cases ξ with
    | nil => simp at hξ
    | cons a t =>
      cases ξ' with
      | nil => simp at hξ'
      | cons a' t' =>
        unfold sU at h
        simp only [List.tail_cons] at h
        have hl : t.length = t'.length := by
          simp only [List.length_cons] at hξ hξ'
          omega
        obtain ⟨h1, h2⟩ := List.append_inj h hl
        subst h1
        simp only [bdot, List.cons.injEq, and_true, Bool.true_and] at h2
        have : a = a' := by
          cases a <;> cases a' <;> cases bdot c' t <;> simp_all
        rw [this]

theorem sv_add (c : List Bool) (a b : Nat) (h : sv c a = sv c b) :
    ∀ t : Nat, sv c (a + t) = sv c (b + t)
  | 0 => h
  | t + 1 => by
      show sstep c (sv c (a + t)) = sstep c (sv c (b + t))
      rw [sv_add c a b h t]

theorem sv_period (c : List Bool) (Q : Nat) (hper : sv c Q = sv c 0) (j : Nat) :
    sv c (j + Q) = sv c j := by
  have h := sv_add c Q 0 hper j
  rw [Nat.zero_add, Nat.add_comm] at h
  exact h

theorem sv_mul (c : List Bool) (Q : Nat) (hper : sv c Q = sv c 0) (j : Nat) :
    ∀ t : Nat, sv c (j + Q * t) = sv c j
  | 0 => by simp
  | t + 1 => by
      have e : j + Q * (t + 1) = (j + Q * t) + Q := by
        rw [Nat.mul_succ]
        omega
      rw [e, sv_period c Q hper, sv_mul c Q hper j t]

theorem sv_mod (c : List Bool) (Q : Nat) (hper : sv c Q = sv c 0) (a : Nat) :
    sv c a = sv c (a % Q) := by
  have h := sv_mul c Q hper (a % Q) (a / Q)
  rw [Nat.mod_add_div] at h
  exact h

/-- `y, τ y, …, τ^(n−1) y` are all different from `u`. -/
def noRet (c u : List Bool) : Nat → List Bool → Bool
  | 0, _ => true
  | n + 1, y => (y != u) && noRet c u n (sstep c y)

theorem noRet_spec (c u : List Bool) : ∀ (n p : Nat), noRet c u n (sv c p) = true →
    ∀ i : Nat, i < n → sv c (p + i) ≠ u
  | 0, _, _, i, hi => by omega
  | n + 1, p, h, i, hi => by
      simp only [noRet, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      cases i with
      | zero => exact h.1
      | succ i =>
        have h3 := noRet_spec c u n (p + 1) h.2 i (by omega)
        have e : p + (i + 1) = p + 1 + i := by omega
        rw [e]
        exact h3

theorem sv_eq_iff (c : List Bool) (Q : Nat) (hQ : 0 < Q) (hper : sv c Q = sv c 0)
    (hnr : noRet c (sv c 0) (Q - 1) (sv c 1) = true) (a b : Nat) :
    sv c a = sv c b ↔ a % Q = b % Q := by
  have key : ∀ a' b' : Nat, a' < b' → b' < Q → sv c a' ≠ sv c b' := by
    intro a' b' hab hb h
    have h1 := sv_add c a' b' h (Q - a')
    have e1 : a' + (Q - a') = Q := by omega
    have e2 : b' + (Q - a') = (b' - a') + Q := by omega
    rw [e1, e2, sv_period c Q hper, hper] at h1
    have h2 := noRet_spec c (sv c 0) (Q - 1) 1 hnr (b' - a' - 1) (by omega)
    have e3 : 1 + (b' - a' - 1) = b' - a' := by omega
    rw [e3] at h2
    exact h2 h1.symm
  constructor
  · intro h
    have h' : sv c (a % Q) = sv c (b % Q) := by
      rw [← sv_mod c Q hper a, ← sv_mod c Q hper b, h]
    have ha := Nat.mod_lt a hQ
    have hb := Nat.mod_lt b hQ
    generalize a % Q = a' at *
    generalize b % Q = b' at *
    rcases Nat.lt_trichotomy a' b' with hlt | heq | hgt
    · exact absurd h' (key a' b' hlt hb)
    · exact heq
    · exact absurd h'.symm (key b' a' hgt ha)
  · intro h
    rw [sv_mod c Q hper a, sv_mod c Q hper b, h]

/-! ## Independence of the contrasts of a column -/

/-- No nonzero run of length `m` is orthogonal to all contrasts of `s`. -/
def kerOK (m : Nat) (s : List (Int × List Bool)) : Bool :=
  (allBits m).all (fun x => (x == List.replicate m false) || s.any (fun a => bdot a.2 x))

theorem inj_of_kerOK (m : Nat) (s : List (Int × List Bool)) (hk : kerOK m s = true) :
    ∀ x ∈ allBits m, ∀ x' ∈ allBits m,
      s.map (fun a => bdot a.2 x) = s.map (fun a => bdot a.2 x') → x = x' := by
  intro x hx x' hx' h
  have lx := (mem_allBits m x).mp hx
  have lx' := (mem_allBits m x').mp hx'
  have lz : (vxor x x').length = m := by rw [length_vxor x x' (by omega), lx]
  have hz := (mem_allBits m _).mpr lz
  unfold kerOK at hk
  rw [List.all_eq_true] at hk
  have h1 := hk _ hz
  rw [Bool.or_eq_true] at h1
  have h2 : ¬ (s.any (fun a => bdot a.2 (vxor x x')) = true) := by
    rw [List.any_eq_true]
    rintro ⟨a, ha, hb⟩
    have e := List.map_inj_left.mp h a ha
    rw [bdot_comm, bdot_vxor x x' a.2 (by omega), bdot_comm x, bdot_comm x', e] at hb
    simp at hb
  rcases h1 with h1 | h1
  · have e : vxor x x' = List.replicate m false := by simpa using h1
    exact eq_of_vxor_zeros x x' (by omega) (by rw [e, lx])
  · exact absurd h1 h2

/-! ## Blocks, rows and columns -/

/-- The terms `T` (weight, exponent) of one block with head `h`, turned by `j`. -/
def blk (v : Nat → List Bool) (h : List Bool) (T : List (Int × Nat)) (j : Nat) :
    List (Int × List Bool) :=
  T.map (fun t => (t.1, h ++ v (j + t.2)))

/-- One row of the array: the terms of the four blocks. -/
abbrev Row := List (Int × Nat) × List (Int × Nat) × List (Int × Nat) × List (Int × Nat)

/-- The column of the row `R` with turn `j`. -/
def specOf (v : Nat → List Bool) (R : Row) (j : Nat) : List (Int × List Bool) :=
  blk v [false, false] R.1 j ++ blk v [true, false] R.2.1 j ++ blk v [false, true] R.2.2.1 j
    ++ blk v [true, true] R.2.2.2 j

theorem ipG_blk (Q : Nat) (v : Nat → List Bool) (hv : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q)
    (h h' : List Bool) (hl : h.length = h'.length) (T T' : List (Int × Nat)) (j j' : Nat) :
    ipG eqB (blk v h T j) (blk v h' T' j') = if h = h' then ipG (cong Q j j') T T' else 0 := by
  unfold blk
  split
  · next heq =>
    subst heq
    refine ipG_map_map eqB (cong Q j j') (fun e => h ++ v (j + e)) (fun e => h ++ v (j' + e)) T T' ?_
    intro a _ b _
    unfold eqB cong
    exact decide_eq_decide.mpr (by rw [List.append_cancel_left_eq, hv])
  · next hne =>
    rw [ipG_map_map eqB (fun _ _ => false) (fun e => h ++ v (j + e)) (fun e => h' ++ v (j' + e)) T T'
      ?_, ipG_false]
    intro a _ b _
    unfold eqB
    rw [decide_eq_false_iff_not]
    intro e
    exact hne (List.append_inj e hl).1

theorem cong_shift (Q j j' : Nat) (hj' : j' ≤ Q) (e e' : Nat) :
    cong Q j j' e e' = cong Q ((j + (Q - j')) % Q) 0 e e' := by
  unfold cong
  apply decide_eq_decide.mpr
  rw [← add_mod_cancel_iff Q (j + e) (j' + e') (Q - j')]
  have e1 : j' + e' + (Q - j') = e' + Q := by omega
  have e2 : j + e + (Q - j') = (j + (Q - j')) + e := by omega
  rw [e1, e2, Nat.add_mod_right, Nat.zero_add, Nat.mod_add_mod]

/-- The entry of (array) · (array)ᵀ for the rows `R`, `R'` and the turn `δ`. -/
def corr (Q δ : Nat) (R R' : Row) : Int :=
  ipG (cong Q δ 0) R.1 R'.1 + ipG (cong Q δ 0) R.2.1 R'.2.1 + ipG (cong Q δ 0) R.2.2.1 R'.2.2.1
    + ipG (cong Q δ 0) R.2.2.2 R'.2.2.2

theorem ip_specOf (Q : Nat) (v : Nat → List Bool) (hv : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q)
    (R R' : Row) (j j' : Nat) (hj' : j' ≤ Q) :
    ipG eqB (specOf v R j) (specOf v R' j') = corr Q ((j + (Q - j')) % Q) R R' := by
  have hc : ∀ T T' : List (Int × Nat),
      ipG (cong Q j j') T T' = ipG (cong Q ((j + (Q - j')) % Q) 0) T T' :=
    fun T T' => ipG_congr _ _ T T' (fun a _ b _ => cong_shift Q j j' hj' a.2 b.2)
  unfold specOf corr
  simp [ipG_append_left, ipG_append_right, ipG_blk Q v hv, hc]
  omega

/-! ## The conditions, as computations -/

/-- The weights of a row are `±1, …, ±2^(m−1)`, each once, and the contrasts of its column with turn 0
are independent. -/
def rowOK (m : Nat) (v : Nat → List Bool) (R : Row) : Bool :=
  decide ((((R.1 ++ R.2.1 ++ R.2.2.1 ++ R.2.2.2).map Prod.fst).map Int.natAbs).Perm (pows m))
    && kerOK m (specOf v R 0)

/-- The turns `δ < Q` at which a term of `T` and a term of `T'` meet. -/
def cands (Q : Nat) (T T' : List (Int × Nat)) : List Nat :=
  T.flatMap (fun a => T'.map (fun b => (b.2 + (Q - a.2 % Q)) % Q))

/-- The turns at which the entry of the product for two rows can be different from zero. -/
def candsRow (Q : Nat) (R R' : Row) : List Nat :=
  cands Q R.1 R'.1 ++ cands Q R.2.1 R'.2.1 ++ cands Q R.2.2.1 R'.2.2.1 ++ cands Q R.2.2.2 R'.2.2.2

/-- Two different rows: every entry of the product is zero. -/
def crossOK (Q : Nat) (R R' : Row) : Bool := (candsRow Q R R').all (fun δ => corr Q δ R R' == 0)

/-- A row with itself: every entry of the product off the diagonal is zero. -/
def selfOK (Q : Nat) (R : Row) : Bool := (candsRow Q R R).all (fun δ => δ == 0 || corr Q δ R R == 0)

theorem ipG_zero_of_not_mem (Q δ : Nat) (hδ : δ < Q) (T T' : List (Int × Nat))
    (h : δ ∉ cands Q T T') : ipG (cong Q δ 0) T T' = 0 := by
  rw [ipG_congr (cong Q δ 0) (fun _ _ => false) T T' ?_, ipG_false]
  intro a ha b hb
  unfold cong
  rw [decide_eq_false_iff_not]
  intro e
  apply h
  unfold cands
  rw [List.mem_flatMap]
  refine ⟨a, ha, ?_⟩
  rw [List.mem_map]
  refine ⟨b, hb, ?_⟩
  rw [Nat.zero_add, mod_eq_iff] at e
  obtain ⟨x, y, e⟩ := e
  have hr := Nat.mod_lt a.2 (by omega : 0 < Q)
  have hd := Nat.div_add_mod a.2 Q
  have h1 : (b.2 + (Q - a.2 % Q)) % Q = δ % Q := by
    rw [mod_eq_iff]
    refine ⟨y, a.2 / Q + x + 1, ?_⟩
    have h2 : Q * (a.2 / Q + x + 1) = Q * (a.2 / Q) + Q * x + Q := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [h2]
    generalize a.2 % Q = r0 at *
    generalize Q * (a.2 / Q) = A at *
    generalize Q * x = X at *
    generalize Q * y = Y at *
    omega
  rw [h1, Nat.mod_eq_of_lt hδ]

theorem corr_zero_of_not_mem (Q δ : Nat) (hδ : δ < Q) (R R' : Row) (h : δ ∉ candsRow Q R R') :
    corr Q δ R R' = 0 := by
  unfold candsRow at h
  simp only [List.mem_append, not_or] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold corr
  rw [ipG_zero_of_not_mem Q δ hδ _ _ h1, ipG_zero_of_not_mem Q δ hδ _ _ h2,
    ipG_zero_of_not_mem Q δ hδ _ _ h3, ipG_zero_of_not_mem Q δ hδ _ _ h4]
  rfl

theorem crossOK_spec (Q : Nat) (R R' : Row) (h : crossOK Q R R' = true) (δ : Nat) (hδ : δ < Q) :
    corr Q δ R R' = 0 := by
  by_cases hm : δ ∈ candsRow Q R R'
  · unfold crossOK at h
    rw [List.all_eq_true] at h
    simpa using h δ hm
  · exact corr_zero_of_not_mem Q δ hδ R R' hm

theorem selfOK_spec (Q : Nat) (R : Row) (h : selfOK Q R = true) (δ : Nat) (hδ : δ < Q) (h0 : δ ≠ 0) :
    corr Q δ R R = 0 := by
  by_cases hm : δ ∈ candsRow Q R R
  · unfold selfOK at h
    rw [List.all_eq_true] at h
    have h1 := h δ hm
    rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact absurd (by simpa using h1) h0
    · simpa using h1
  · exact corr_zero_of_not_mem Q δ hδ R R hm

def rowsOK (Q : Nat) : List Row → Bool
  | [] => true
  | R :: rest => selfOK Q R && rest.all (fun R' => crossOK Q R R') && rowsOK Q rest

/-- The columns: for every row and every turn `j < Q`. -/
def arraySpecs (v : Nat → List Bool) (Q : Nat) (rows : List Row) : List (List (Int × List Bool)) :=
  rows.flatMap (fun R => (List.range Q).map (specOf v R))

theorem length_arraySpecs (v : Nat → List Bool) (Q : Nat) :
    ∀ rows : List Row, (arraySpecs v Q rows).length = rows.length * Q
  | [] => by simp [arraySpecs]
  | R :: rest => by
      have ih := length_arraySpecs v Q rest
      unfold arraySpecs at ih ⊢
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range,
        List.length_cons, Nat.succ_mul]
      omega

/-! ## The columns are permutations of the levels -/

theorem map_fst_blk (v : Nat → List Bool) (h : List Bool) (T : List (Int × Nat)) (j : Nat) :
    (blk v h T j).map Prod.fst = T.map Prod.fst := by
  unfold blk
  rw [List.map_map]
  rfl

theorem map_fst_specOf (v : Nat → List Bool) (R : Row) (j : Nat) :
    (specOf v R j).map Prod.fst = (R.1 ++ R.2.1 ++ R.2.2.1 ++ R.2.2.2).map Prod.fst := by
  unfold specOf
  simp only [List.map_append, map_fst_blk]

theorem digits_blk (r : Nat) (v : Nat → List Bool) (U : List Bool → List Bool)
    (hU : ∀ ξ : List Bool, ξ.length = r → (U ξ).length = r)
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = r → bdot (v (j + 1)) ξ = bdot (v j) (U ξ))
    (h : List Bool) (T : List (Int × Nat)) (j : Nat) (δ ξ : List Bool) (hδ : h.length = δ.length)
    (hξ : ξ.length = r) :
    (blk v h T j).map (fun a => bdot a.2 (δ ++ ξ))
      = (blk v h T 0).map (fun a => bdot a.2 (δ ++ iterU U j ξ)) := by
  unfold blk
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp]
  rw [bdot_append _ _ _ _ hδ, bdot_append _ _ _ _ hδ, adj_iterU r v U hU hadj j t.2 ξ hξ,
    Nat.zero_add]

/-- The turn `j` is a change of the runs: the values of the contrasts of the column with turn `j`
at the run `δ ++ ξ` are those of the column with turn 0 at the run `δ ++ U^j ξ`. -/
theorem digits_turn (r : Nat) (v : Nat → List Bool) (U : List Bool → List Bool)
    (hU : ∀ ξ : List Bool, ξ.length = r → (U ξ).length = r)
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = r → bdot (v (j + 1)) ξ = bdot (v j) (U ξ))
    (R : Row) (j : Nat) (δ ξ : List Bool) (hδ : δ.length = 2) (hξ : ξ.length = r) :
    (specOf v R j).map (fun a => bdot a.2 (δ ++ ξ))
      = (specOf v R 0).map (fun a => bdot a.2 (δ ++ iterU U j ξ)) := by
  unfold specOf
  simp only [List.map_append]
  rw [digits_blk r v U hU hadj _ R.1 j δ ξ (by simp [hδ]) hξ,
    digits_blk r v U hU hadj _ R.2.1 j δ ξ (by simp [hδ]) hξ,
    digits_blk r v U hU hadj _ R.2.2.1 j δ ξ (by simp [hδ]) hξ,
    digits_blk r v U hU hadj _ R.2.2.2 j δ ξ (by simp [hδ]) hξ]

theorem latin_specOf (r : Nat) (v : Nat → List Bool) (U : List Bool → List Bool)
    (hU : ∀ ξ : List Bool, ξ.length = r → (U ξ).length = r)
    (hinj : ∀ ξ ξ' : List Bool, ξ.length = r → ξ'.length = r → U ξ = U ξ' → ξ = ξ')
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = r → bdot (v (j + 1)) ξ = bdot (v j) (U ξ))
    (R : Row) (hR : rowOK (r + 2) v R = true) (j : Nat) :
    ((allBits (r + 2)).map (colval (specOf v R j))).Perm (levels (2 ^ (r + 2))) := by
  unfold rowOK at hR
  rw [Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨hW, hk⟩ := hR
  have hlen : (specOf v R j).length = r + 2 := by
    have h1 := hW.length_eq
    rw [List.length_map, List.length_map] at h1
    have h2 : ((specOf v R j).map Prod.fst).length = (pows (r + 2)).length := by
      rw [map_fst_specOf, List.length_map, h1]
    rw [List.length_map] at h2
    rw [h2]
    simp [pows]
  refine latin_core (r + 2) (specOf v R j) hlen (by rw [map_fst_specOf]; exact hW) ?_
  intro x hx x' hx' h
  have lx := (mem_allBits _ x).mp hx
  have lx' := (mem_allBits _ x').mp hx'
  have ex : x = x.take 2 ++ x.drop 2 := (List.take_append_drop 2 x).symm
  have ex' : x' = x'.take 2 ++ x'.drop 2 := (List.take_append_drop 2 x').symm
  have l1 : (x.take 2).length = 2 := by rw [List.length_take]; omega
  have l2 : (x.drop 2).length = r := by rw [List.length_drop]; omega
  have l1' : (x'.take 2).length = 2 := by rw [List.length_take]; omega
  have l2' : (x'.drop 2).length = r := by rw [List.length_drop]; omega
  rw [ex, ex', digits_turn r v U hU hadj R j _ _ l1 l2,
    digits_turn r v U hU hadj R j _ _ l1' l2'] at h
  have m1 : x.take 2 ++ iterU U j (x.drop 2) ∈ allBits (r + 2) := by
    rw [mem_allBits, List.length_append, l1, len_iterU r U hU j _ l2]
    omega
  have m2 : x'.take 2 ++ iterU U j (x'.drop 2) ∈ allBits (r + 2) := by
    rw [mem_allBits, List.length_append, l1', len_iterU r U hU j _ l2']
    omega
  have h3 := inj_of_kerOK (r + 2) (specOf v R 0) hk _ m1 _ m2 h
  obtain ⟨h4, h5⟩ := List.append_inj h3 (by rw [l1, l1'])
  have h6 := inj_iterU r U hU hinj j _ _ l2 l2' h5
  rw [ex, ex', h4, h6]

/-! ## The columns are mutually orthogonal -/

theorem ipG_eqB_symm (s s' : List (Int × List Bool)) : ipG eqB s s' = ipG eqB s' s := by
  rw [ipG_swap]
  exact ipG_congr _ _ _ _ (fun a _ b _ => by
    unfold eqB
    exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩)

theorem pairwise_arraySpecs (Q : Nat) (v : Nat → List Bool)
    (hv : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q) :
    ∀ rows : List Row, rowsOK Q rows = true →
      (arraySpecs v Q rows).Pairwise (fun s s' => ipG eqB s s' = 0)
  | [], _ => by simp [arraySpecs]
  | R :: rest, h => by
      unfold rowsOK at h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hself, hcross⟩, hrest⟩ := h
      have ih := pairwise_arraySpecs Q v hv rest hrest
      unfold arraySpecs at ih ⊢
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih, ?_⟩
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := Q))
        intro j j' hj hj' hlt
        rw [List.mem_range] at hj hj'
        rw [ip_specOf Q v hv R R j j' (by omega)]
        have e : (j + (Q - j')) % Q = j + (Q - j') := Nat.mod_eq_of_lt (by omega)
        rw [e]
        exact selfOK_spec Q R hself _ (by omega) (by omega)
      · intro s hs s' hs'
        rw [List.mem_map] at hs
        obtain ⟨j, hj, rfl⟩ := hs
        rw [List.mem_flatMap] at hs'
        obtain ⟨R', hR', hs'⟩ := hs'
        rw [List.mem_map] at hs'
        obtain ⟨j', hj', rfl⟩ := hs'
        rw [List.mem_range] at hj hj'
        rw [ip_specOf Q v hv R R' j j' (by omega)]
        rw [List.all_eq_true] at hcross
        exact crossOK_spec Q R R' (hcross R' hR') _ (Nat.mod_lt _ (by omega))

/-! ## Proposition 5 -/

theorem length_blk_mem (v : Nat → List Bool) (r : Nat) (hv : ∀ j : Nat, (v j).length = r)
    (h : List Bool) (hh : h.length = 2) (T : List (Int × Nat)) (j : Nat) :
    ∀ a ∈ blk v h T j, a.2.length = r + 2 := by
  intro a ha
  unfold blk at ha
  rw [List.mem_map] at ha
  obtain ⟨t, _, rfl⟩ := ha
  simp only [List.length_append, hh, hv]
  omega

/-- **Proposition 5.**  `c` gives the field with `2^r` elements by a shift register, `Q = 2^r − 1`
is the order of `τ`, and `rows` are rows of the array.  If the weights of every row are
`±1, …, ±2^(r+1)`, each once, the contrasts of its column with turn 0 are independent, and the product
of the array with its transpose is diagonal, the columns form an orthogonal Latin hypercube with
`2^(r+2)` runs and `rows.length · Q` columns. -/
theorem array_isOLH (r Q : Nat) (c : List Bool) (rows : List Row)
    (hc : c.length = r) (hr : 0 < r) (hc0 : c.headD false = true) (hQ : 0 < Q)
    (hper : sv c Q = sv c 0) (hnr : noRet c (sv c 0) (Q - 1) (sv c 1) = true)
    (hrows : rows.all (fun R => rowOK (r + 2) (sv c) R) = true)
    (hcorr : rowsOK Q rows = true) :
    IsOLH (2 ^ (r + 2)) (rows.length * Q) (design (r + 2) (arraySpecs (sv c) Q rows)) := by
  have hcl : 0 < c.length := by omega
  have hv := sv_eq_iff c Q hQ hper hnr
  have hlv : ∀ j : Nat, (sv c j).length = r := fun j => by rw [len_sv c hcl j, hc]
  have hU : ∀ ξ : List Bool, ξ.length = r → (sU c ξ).length = r :=
    fun ξ h => by rw [len_sU c ξ (by omega) hcl, hc]
  have hinj : ∀ ξ ξ' : List Bool, ξ.length = r → ξ'.length = r → sU c ξ = sU c ξ' → ξ = ξ' :=
    fun ξ ξ' h h' e => inj_sU c ξ ξ' hc0 (by omega) (by omega) e
  have hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = r →
      bdot (sv c (j + 1)) ξ = bdot (sv c j) (sU c ξ) :=
    fun j ξ h => adj_sstep c (sv c j) ξ (len_sv c hcl j) (by omega) hcl
  rw [List.all_eq_true] at hrows
  have hmem : ∀ s ∈ arraySpecs (sv c) Q rows, ∃ R ∈ rows, ∃ j : Nat, s = specOf (sv c) R j := by
    intro s hs
    unfold arraySpecs at hs
    rw [List.mem_flatMap] at hs
    obtain ⟨R, hR, hs⟩ := hs
    rw [List.mem_map] at hs
    obtain ⟨j, _, rfl⟩ := hs
    exact ⟨R, hR, j, rfl⟩
  refine design_isOLH (r + 2) (rows.length * Q) _ (length_arraySpecs _ Q rows) ?_ ?_ ?_
  · intro s hs a ha
    obtain ⟨R, _, j, rfl⟩ := hmem s hs
    unfold specOf at ha
    simp only [List.mem_append] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact length_blk_mem _ r hlv _ rfl _ j a ha
    · exact length_blk_mem _ r hlv _ rfl _ j a ha
    · exact length_blk_mem _ r hlv _ rfl _ j a ha
    · exact length_blk_mem _ r hlv _ rfl _ j a ha
  · intro s hs
    obtain ⟨R, hR, j, rfl⟩ := hmem s hs
    exact latin_specOf r (sv c) (sU c) hU hinj hadj R (hrows R hR) j
  · intro i j hi hj hij
    have hp := List.pairwise_iff_getElem.mp (pairwise_arraySpecs Q (sv c) hv rows hcorr)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hp i j hi hj h
    · rw [ipG_eqB_symm]
      exact hp j i hj hi h

end OLHArr
