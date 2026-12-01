import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import OLH

/-!
# A design as a function of row and column

`ent rows i l` is the entry in row `i` and column `l`, and `colN n` is the squared length
`S = n(n² − 1)/3` of a column (`three_colN`).  For an orthogonal Latin hypercube, `olh_orth` and
`olh_sum` say that the columns are orthogonal with squared length `S` and sum to zero, as statements
about finite sums.  Used for Proposition 5 and for Theorem 5.
-/

open Finset

namespace OLHDist

/-! ## From lists to sums -/

theorem list_sum_range (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem dot_map (L : List ℕ) (f g : ℕ → ℤ) :
    OLH.dot (L.map f) (L.map g) = (L.map (fun i => f i * g i)).sum := by
  induction L with
  | nil => simp [OLH.dot]
  | cons a L ih => simp [OLH.dot, ih]

theorem range_map_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

theorem zipWith_map_same {α β : Type} (f : β → β → β) (g h : α → β) (L : List α) :
    List.zipWith f (L.map g) (L.map h) = L.map (fun a => f (g a) (h a)) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- The entry in row `i` and column `l`. -/
def ent (rows : List (List Int)) (i l : ℕ) : ℤ := (rows.getD i []).getD l 0

theorem col_eq (rows : List (List Int)) (n : ℕ) (hn : rows.length = n) (l : ℕ) :
    OLH.col rows l = (List.range n).map (fun i => ent rows i l) := by
  unfold OLH.col ent
  conv_lhs => rw [← range_map_getD rows []]
  rw [List.map_map, hn]
  rfl

theorem sum_levels (m : ℕ) (c : ℤ) : ∑ i ∈ range m, (2 * (i : ℤ) - c) = m * (m - 1) - m * c := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_levels_sq (m : ℕ) (c : ℤ) :
    3 * ∑ i ∈ range m, (2 * (i : ℤ) - c) * (2 * (i : ℤ) - c)
      = 2 * m * (m - 1) * (2 * m - 1) - 6 * c * m * (m - 1) + 3 * m * c ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- The squared length of a column. -/
def colN (n : ℕ) : ℤ := ∑ i ∈ range n, (2 * (i : ℤ) - ((n : ℤ) - 1)) * (2 * (i : ℤ) - ((n : ℤ) - 1))

theorem three_colN (n : ℕ) : 3 * colN n = n * ((n : ℤ) ^ 2 - 1) := by
  unfold colN; rw [sum_levels_sq]; ring

theorem levels_eq (n : ℕ) :
    OLH.levels n = (List.range n).map (fun (i : ℕ) => 2 * (i : ℤ) - ((n : ℤ) - 1)) := rfl

section olh

variable {n k : ℕ} {rows : List (List Int)} (h : OLH.IsOLH n k rows)

include h in
theorem olh_orth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range n, ent rows i l * ent rows i l' = if l = l' then colN n else 0 := by
  obtain ⟨hlen, _, hperm, horth⟩ := h
  intro l hl l' hl'
  have hl0 := Finset.mem_range.mp hl
  have hl0' := Finset.mem_range.mp hl'
  by_cases e : l = l'
  · subst e
    simp only [ite_true]
    have hp := hperm l hl0
    have := (hp.map (fun v : ℤ => v * v)).sum_eq
    rw [col_eq rows n hlen l, levels_eq, List.map_map, List.map_map, list_sum_range, list_sum_range] at this
    simpa [colN, Function.comp] using this
  · simp only [ite_eq_right e]
    have := horth l hl0 l' hl0' e
    rw [col_eq rows n hlen l, col_eq rows n hlen l', dot_map, list_sum_range] at this
    exact this

include h in
theorem olh_sum : ∀ l ∈ range k, ∑ i ∈ range n, ent rows i l = 0 := by
  obtain ⟨hlen, _, hperm, _⟩ := h
  intro l hl
  have hp := hperm l (Finset.mem_range.mp hl)
  have := hp.sum_eq
  rw [col_eq rows n hlen l, levels_eq, list_sum_range, list_sum_range, sum_levels] at this
  rw [this]; ring

end olh

theorem colN_pos (n : ℕ) (hn : 2 ≤ n) : 0 < colN n := by
  have h3 := three_colN n
  have h2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have : 0 < (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by nlinarith
  linarith

end OLHDist
