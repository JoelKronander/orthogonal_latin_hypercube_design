import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import OLH_maximin

/-!
# Lemma 1, the part without fields: from an array to a design

Let `X` be a set of `q ^ d` runs and let `ℓ e : X → {0, …, q - 1}`, for `e < t * d`, be
columns of symbols such that

* (`h1`) two different columns are balanced against each other: `Σ_x f(ℓ e x) g(ℓ e' x) = 0`
  whenever `Σ_u f u = 0`;
* (`h2`) every column is balanced: `Σ_x f(ℓ e x) = 0` whenever `Σ_u f u = 0`;
* (`h3`) for every `m < t` the `d` columns `ℓ (d m), …, ℓ (d m + d - 1)` together separate
  the runs.

Then an orthogonal Latin hypercube with `q` runs and `p` columns gives one with `q ^ d` runs
and `t * p` columns (`array_isOLH`).  The column `(m, j)` of the new design has the entries
`Σ_r q^r φ_j(ℓ (d m + r) x)`, where `φ_j` is the column `j` of the given design read as a
function of the symbol.  This is the second half of the proof of Lemma 1 of the paper; the
first half, which builds the columns `ℓ` from a finite field, is in `OLH_lemma1.lean`.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHLemma1

open Finset OLH OLHDist

/-! ## Numbers written in base `q` -/

/-- The number with the base-`q` digits `a 0, …, a (d - 1)`. -/
def digitSum (q d : ℕ) (a : ℕ → ℕ) : ℕ := ∑ r ∈ range d, q ^ r * a r

theorem digitSum_succ (q d : ℕ) (a : ℕ → ℕ) :
    digitSum q (d + 1) a = digitSum q d a + q ^ d * a d := by
  unfold digitSum
  rw [Finset.sum_range_succ]

theorem digitSum_lt (q : ℕ) (a : ℕ → ℕ) :
    ∀ d, (∀ r, r < d → a r < q) → digitSum q d a < q ^ d := by
  intro d
  induction d with
  | zero =>
      intro _
      simp [digitSum]
  | succ d ih =>
      intro ha
      have h1 := ih (fun r hr => ha r (by omega))
      have h2 : a d + 1 ≤ q := ha d (by omega)
      rw [digitSum_succ]
      calc digitSum q d a + q ^ d * a d < q ^ d + q ^ d * a d := Nat.add_lt_add_right h1 _
        _ = q ^ d * (a d + 1) := by ring
        _ ≤ q ^ d * q := Nat.mul_le_mul_left _ h2
        _ = q ^ (d + 1) := by ring

theorem digitSum_inj (q : ℕ) (a b : ℕ → ℕ) :
    ∀ d, (∀ r, r < d → a r < q) → (∀ r, r < d → b r < q) →
      digitSum q d a = digitSum q d b → ∀ r, r < d → a r = b r := by
  intro d
  induction d with
  | zero =>
      intro _ _ _ r hr
      omega
  | succ d ih =>
      intro ha hb h r hr
      have la := digitSum_lt q a d (fun r hr => ha r (by omega))
      have lb := digitSum_lt q b d (fun r hr => hb r (by omega))
      rw [digitSum_succ, digitSum_succ] at h
      have hpos : 0 < q ^ d := by omega
      have e1 : (digitSum q d a + q ^ d * a d) / q ^ d = a d := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt la, Nat.zero_add]
      have e2 : (digitSum q d b + q ^ d * b d) / q ^ d = b d := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt lb, Nat.zero_add]
      have hd : a d = b d := by rw [← e1, ← e2, h]
      have hs : digitSum q d a = digitSum q d b := by
        rw [hd] at h
        omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h' | h'
      · exact ih (fun r hr => ha r (by omega)) (fun r hr => hb r (by omega)) hs r h'
      · rw [h']
        exact hd

/-! ## Indices `d m + r` -/

theorem idx_lt {t d m r : ℕ} (hm : m < t) (hr : r < d) : d * m + r < t * d := by
  calc d * m + r < d * m + d := by omega
    _ = d * (m + 1) := by ring
    _ ≤ d * t := Nat.mul_le_mul_left d hm
    _ = t * d := by ring

theorem idx_inj {d m m' r r' : ℕ} (hr : r < d) (hr' : r' < d)
    (h : d * m + r = d * m' + r') : m = m' ∧ r = r' := by
  have hd : 0 < d := by omega
  have e1 : (d * m + r) / d = m := by
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  have e2 : (d * m' + r') / d = m' := by
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr', Nat.add_zero]
  have em : m = m' := by rw [← e1, ← e2, h]
  refine ⟨em, ?_⟩
  rw [em] at h
  omega

/-! ## The given design as functions of the symbol -/

/-- `ψ_j(u)`: the entry in row `u`, column `j` is the level `2 ψ_j(u) - (q - 1)`. -/
def half (q : ℕ) (rows : List (List ℤ)) (j u : ℕ) : ℕ :=
  ((ent rows u j + ((q : ℤ) - 1)) / 2).toNat

theorem levels_nodup (n : ℕ) : (levels n).Nodup := by
  rw [levels_eq]
  refine List.Nodup.map ?_ List.nodup_range
  intro a b h
  have h' : 2 * (a : ℤ) - ((n : ℤ) - 1) = 2 * (b : ℤ) - ((n : ℤ) - 1) := h
  omega

section base

variable {q p : ℕ} {rows : List (List ℤ)} (h : IsOLH q p rows)

include h in
theorem ent_eq {j u : ℕ} (hj : j < p) (hu : u < q) :
    ent rows u j = 2 * (half q rows j u : ℤ) - ((q : ℤ) - 1) ∧ half q rows j u < q := by
  obtain ⟨hlen, _, hperm, _⟩ := h
  have hp := hperm j hj
  rw [col_eq rows q hlen j] at hp
  have hmem : ent rows u j ∈ levels q :=
    hp.subset (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
  rw [levels_eq] at hmem
  obtain ⟨i, hi, hie⟩ := List.mem_map.mp hmem
  have hi' := List.mem_range.mp hi
  have hie' : 2 * (i : ℤ) - ((q : ℤ) - 1) = ent rows u j := hie
  unfold half
  rw [← hie']
  constructor <;> omega

include h in
theorem half_inj {j u u' : ℕ} (hj : j < p) (hu : u < q) (hu' : u' < q)
    (e : half q rows j u = half q rows j u') : u = u' := by
  have e1 := (ent_eq h hj hu).1
  have e2 := (ent_eq h hj hu').1
  obtain ⟨hlen, _, hperm, _⟩ := h
  have hp := hperm j hj
  rw [col_eq rows q hlen j] at hp
  have hnd : ((List.range q).map (fun i => ent rows i j)).Nodup :=
    hp.nodup_iff.mpr (levels_nodup q)
  exact List.inj_on_of_nodup_map hnd (List.mem_range.mpr hu) (List.mem_range.mpr hu')
    (by rw [e1, e2, e])

end base

/-! ## Rows indexed by a finite type -/

theorem col_rows {X : Type*} (xs : List X) (n : ℕ) (F : X → ℕ → ℤ) {c : ℕ} (hc : c < n) :
    col (xs.map (fun x => (List.range n).map (fun c => F x c))) c = xs.map (fun x => F x c) := by
  unfold col
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  simp [List.getD_eq_getElem?_getD, hc]

theorem dot_mapX {X : Type*} (xs : List X) (f g : X → ℤ) :
    dot (xs.map f) (xs.map g) = (xs.map (fun x => f x * g x)).sum := by
  induction xs with
  | nil => simp [dot]
  | cons a L ih => simp [dot, ih]

/-! ## The construction -/

/-- From balanced columns of symbols and an OLH(q, p) to an OLH(q^d, t p). -/
theorem array_isOLH {X : Type*} [Fintype X] {q d t p : ℕ} (ℓ : ℕ → X → ℕ)
    (hX : Fintype.card X = q ^ d)
    (hℓ : ∀ e, e < t * d → ∀ x, ℓ e x < q)
    (h1 : ∀ e e', e < t * d → e' < t * d → e ≠ e' → ∀ f g : ℕ → ℤ,
      ∑ u ∈ range q, f u = 0 → ∑ x, f (ℓ e x) * g (ℓ e' x) = 0)
    (h2 : ∀ e, e < t * d → ∀ f : ℕ → ℤ, ∑ u ∈ range q, f u = 0 → ∑ x, f (ℓ e x) = 0)
    (h3 : ∀ m, m < t → ∀ x y, (∀ r, r < d → ℓ (d * m + r) x = ℓ (d * m + r) y) → x = y)
    {rows : List (List ℤ)} (h : IsOLH q p rows) :
    ∃ rows', IsOLH (q ^ d) (t * p) rows' := by
  classical
  let xs : List X := (Finset.univ : Finset X).toList
  have hxs : xs.length = q ^ d := by
    show (Finset.univ : Finset X).toList.length = q ^ d
    rw [Finset.length_toList, Finset.card_univ, hX]
  let De : X → ℕ → ℤ := fun x c =>
    ∑ r ∈ range d, (q : ℤ) ^ r * ent rows (ℓ (d * (c / p) + r) x) (c % p)
  refine ⟨xs.map (fun x => (List.range (t * p)).map (fun c => De x c)), ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, hxs]
  · intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    simp
  · intro c hc
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp at hc
      · exact hp
    have hm : c / p < t := (Nat.div_lt_iff_lt_mul hp).mpr hc
    have hj : c % p < p := Nat.mod_lt _ hp
    rw [col_rows xs (t * p) De hc]
    let G : X → ℕ := fun x =>
      digitSum q d (fun r => half q rows (c % p) (ℓ (d * (c / p) + r) x))
    have hDe : ∀ x, De x c = 2 * (G x : ℤ) - (((q ^ d : ℕ) : ℤ) - 1) := by
      intro x
      have hterm : ∀ r ∈ range d,
          (q : ℤ) ^ r * ent rows (ℓ (d * (c / p) + r) x) (c % p) =
            2 * ((q : ℤ) ^ r * (half q rows (c % p) (ℓ (d * (c / p) + r) x) : ℤ)) -
              (q : ℤ) ^ r * ((q : ℤ) - 1) := by
        intro r hr
        rw [(ent_eq h hj (hℓ _ (idx_lt hm (mem_range.mp hr)) x)).1]
        ring
      show ∑ r ∈ range d, (q : ℤ) ^ r * ent rows (ℓ (d * (c / p) + r) x) (c % p) = _
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, geom_sum_mul]
      simp only [G, digitSum]
      push_cast
      ring
    have hperm : (xs.map G).Perm (List.range (q ^ d)) := by
      apply List.Subperm.perm_of_length_le
      · apply List.Nodup.subperm
        · refine List.Nodup.map_on ?_ (Finset.nodup_toList _)
          intro x _ y _ hxy
          apply h3 (c / p) hm
          intro r hr
          have e := digitSum_inj q _ _ d
            (fun r hr => (ent_eq h hj (hℓ _ (idx_lt hm hr) x)).2)
            (fun r hr => (ent_eq h hj (hℓ _ (idx_lt hm hr) y)).2) hxy r hr
          exact half_inj h hj (hℓ _ (idx_lt hm hr) x) (hℓ _ (idx_lt hm hr) y) e
        · intro n hn
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
          exact List.mem_range.mpr
            (digitSum_lt q _ d (fun r hr => (ent_eq h hj (hℓ _ (idx_lt hm hr) x)).2))
      · rw [List.length_range, List.length_map, hxs]
    have e : xs.map (fun x => De x c) =
        (xs.map G).map (fun i : ℕ => 2 * (i : ℤ) - (((q ^ d : ℕ) : ℤ) - 1)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact hDe x
    rw [e, levels_eq]
    exact hperm.map _
  · intro c hc c' hc' hne
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp at hc
      · exact hp
    have hm : c / p < t := (Nat.div_lt_iff_lt_mul hp).mpr hc
    have hj : c % p < p := Nat.mod_lt _ hp
    have hm' : c' / p < t := (Nat.div_lt_iff_lt_mul hp).mpr hc'
    have hj' : c' % p < p := Nat.mod_lt _ hp
    rw [col_rows xs (t * p) De hc, col_rows xs (t * p) De hc', dot_mapX]
    show ((Finset.univ : Finset X).toList.map (fun x => De x c * De x c')).sum = 0
    rw [Finset.sum_map_toList]
    have key : ∀ r ∈ range d, ∀ r' ∈ range d,
        ∑ x, ent rows (ℓ (d * (c / p) + r) x) (c % p) *
          ent rows (ℓ (d * (c' / p) + r') x) (c' % p) = 0 := by
      intro r hr r' hr'
      have hr0 := mem_range.mp hr
      have hr0' := mem_range.mp hr'
      by_cases he : d * (c / p) + r = d * (c' / p) + r'
      · obtain ⟨em, _⟩ := idx_inj hr0 hr0' he
        have hjj : c % p ≠ c' % p := by
          intro ej
          apply hne
          rw [← Nat.div_add_mod c p, ← Nat.div_add_mod c' p, em, ej]
        rw [← he]
        have ho := olh_orth h (c % p) (mem_range.mpr hj) (c' % p) (mem_range.mpr hj')
        simp only [hjj, ite_false] at ho
        exact h2 _ (idx_lt hm hr0) (fun u => ent rows u (c % p) * ent rows u (c' % p)) ho
      · exact h1 _ _ (idx_lt hm hr0) (idx_lt hm' hr0') he (fun u => ent rows u (c % p))
          (fun u => ent rows u (c' % p)) (olh_sum h (c % p) (mem_range.mpr hj))
    have expand : ∀ x, De x c * De x c' =
        ∑ r ∈ range d, ∑ r' ∈ range d, (q : ℤ) ^ r * (q : ℤ) ^ r' *
          (ent rows (ℓ (d * (c / p) + r) x) (c % p) *
            ent rows (ℓ (d * (c' / p) + r') x) (c' % p)) := by
      intro x
      show (∑ r ∈ range d, (q : ℤ) ^ r * ent rows (ℓ (d * (c / p) + r) x) (c % p)) *
        (∑ r' ∈ range d, (q : ℤ) ^ r' * ent rows (ℓ (d * (c' / p) + r') x) (c' % p)) = _
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro r' _
      ring
    rw [Finset.sum_congr rfl (fun x _ => expand x), Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r' hr'
    rw [← Finset.mul_sum, key r hr r' hr', mul_zero]

end OLHLemma1
