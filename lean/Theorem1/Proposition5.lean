import Mathlib.Algebra.BigOperators.Fin
import OLH.Entries
import Theorem1.HasseMain
import Theorem1.Hilbert

/-!
# Proposition 5: the invariants of rational quadratic forms

`hilb p a b` is the Hilbert symbol `(a, b)_p` of two `p`-adic numbers (`Theorem1/Hilbert.lean`).

`Rp p n k` is the quantity `R_p` of the paper,

`R_p = (S, -1)_p ^ (k (k - 1) / 2) * (S ^ k, -n)_p * (n, -1)_p`,

with `S` the squared length of a column of a design with `n` runs in the integer scaling
(`OLHDist.colN n`, and `3 * colN n = n * (n ^ 2 - 1)` is `OLHDist.three_colN`).

`hasse_condition`: if an OLH(n, k) exists, with `n ≥ 2`, then

1. if `k = n - 1`, then `n * S ^ k` is the square of a rational number, and `R_p = 1` for
   every prime `p`;
2. if `k = n - 2`, then `R_p = 1` for every prime `p`;
3. if `k = n - 3`, then `R_p = 1` for every prime `p` for which `-(n * S ^ k)` is a square
   in the `p`-adic numbers.

`cols_lt_runs`: a design with `n ≥ 2` runs has at most `n - 1` columns.

The proof takes the all-ones vector and the `k` columns as vectors of `F^n` (`design_ortho`),
for `F` the rational or the `p`-adic numbers, and applies `hasse_condition_vectors` of
`Theorem1/HasseMain.lean` with the Hilbert symbol (`hilb_isSymbol`), and with the constant symbol
for the statement on squares.
-/

open OLHHasse

namespace OLHForms

/-! ## From a design to vectors -/

section bridge

open Finset

variable (F : Type*) [Field F]

/-- Column `l` of the array, as a vector of `F^n`. -/
def colv (rows : List (List Int)) (n l : ℕ) : Fin n → F :=
  fun i => ((OLHDist.ent rows i l : ℤ) : F)

/-- The all-ones vector of `F^n`. -/
def onev (n : ℕ) : Fin n → F := fun _ => 1

/-- The `k` columns of the array, as a list of vectors of `F^n`. -/
def colsv (rows : List (List Int)) (n k : ℕ) : List (Fin n → F) :=
  List.ofFn (fun l : Fin k => colv F rows n l)

variable {F}
variable {n k : ℕ} {rows : List (List Int)}

theorem colsv_length : (colsv F rows n k).length = k := by
  unfold colsv
  rw [List.length_ofFn]

theorem mem_colsv {x : Fin n → F} (hx : x ∈ colsv F rows n k) :
    ∃ l : ℕ, l < k ∧ x = colv F rows n l := by
  unfold colsv at hx
  rw [List.mem_ofFn] at hx
  obtain ⟨l, hl⟩ := hx
  exact ⟨l, l.isLt, hl.symm⟩

theorem dot_one_one : dotB n (onev F n) (onev F n) = (n : F) := by
  unfold dotB onev
  simp

theorem dot_one_col (h : OLH.IsOLH n k rows) {l : ℕ} (hl : l < k) :
    dotB n (onev F n) (colv F rows n l) = 0 := by
  unfold dotB onev colv
  simp only [one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((OLHDist.ent rows i l : ℤ) : F)) n, ← Int.cast_sum,
    OLHDist.olh_sum h l (mem_range.mpr hl), Int.cast_zero]

theorem dot_col_col (h : OLH.IsOLH n k rows) {l l' : ℕ} (hl : l < k) (hl' : l' < k) :
    dotB n (colv F rows n l) (colv F rows n l') =
      if l = l' then ((OLHDist.colN n : ℤ) : F) else 0 := by
  unfold dotB colv
  rw [Fin.sum_univ_eq_sum_range
    (fun i => ((OLHDist.ent rows i l : ℤ) : F) * ((OLHDist.ent rows i l' : ℤ) : F)) n]
  have h1 := OLHDist.olh_orth h l (mem_range.mpr hl) l' (mem_range.mpr hl')
  have h2 : ∑ i ∈ range n, ((OLHDist.ent rows i l : ℤ) : F) * ((OLHDist.ent rows i l' : ℤ) : F)
      = ((∑ i ∈ range n, OLHDist.ent rows i l * OLHDist.ent rows i l' : ℤ) : F) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => (Int.cast_mul _ _).symm)
  rw [h2, h1]
  split_ifs
  · rfl
  · exact Int.cast_zero

theorem colN_ne_zero [CharZero F] (hn : 2 ≤ n) : ((OLHDist.colN n : ℤ) : F) ≠ 0 := by
  have h0 := OLHDist.colN_pos n hn
  exact Int.cast_ne_zero.mpr (ne_of_gt h0)

/-- The all-ones vector and the columns of a design are an orthogonal family. -/
theorem design_ortho [CharZero F] (h : OLH.IsOLH n k rows) (hn : 2 ≤ n) :
    Ortho (dotB n) (onev F n :: colsv F rows n k) := by
  have hS : ((OLHDist.colN n : ℤ) : F) ≠ 0 := colN_ne_zero hn
  apply Ortho.cons
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_colsv hy
    exact dot_one_col h hl
  · rw [dot_one_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  · refine ⟨?_, ?_⟩
    · unfold colsv
      rw [List.pairwise_ofFn]
      intro i j hij
      rw [dot_col_col h i.isLt j.isLt, ite_eq_right (Nat.ne_of_lt (Fin.lt_def.mp hij))]
    · intro x hx
      obtain ⟨l, hl, rfl⟩ := mem_colsv hx
      rw [dot_col_col h hl hl, ite_eq_left rfl]
      exact hS

theorem design_lens [CharZero F] (h : OLH.IsOLH n k rows) :
    ∀ c ∈ colsv F rows n k, dotB n c c = ((OLHDist.colN n : ℤ) : F) := by
  intro x hx
  obtain ⟨l, hl, rfl⟩ := mem_colsv hx
  rw [dot_col_col h hl hl, ite_eq_left rfl]

end bridge

/-! ## Proposition 5 -/

/-- The quantity `R_p` of the paper. -/
noncomputable def Rp (p : ℕ) [Fact p.Prime] (n k : ℕ) : ℤ :=
  RR (hilb p) (n : ℚ_[p]) ((OLHDist.colN n : ℤ) : ℚ_[p]) k

/-- Proposition 5 for a field of characteristic zero and a symbol on it. -/
theorem hasse_condition_symbol {F : Type*} [Field F] [CharZero F] {h : F → F → ℤ} (hs : IsSymbol h)
    {n k : ℕ} {rows : List (List Int)} (hd : OLH.IsOLH n k rows) (hn : 2 ≤ n) :
    (k + 1 = n → IsSquare ((n : F) * ((OLHDist.colN n : ℤ) : F) ^ k) ∧
      RR h (n : F) ((OLHDist.colN n : ℤ) : F) k = 1) ∧
    (k + 2 = n → RR h (n : F) ((OLHDist.colN n : ℤ) : F) k = 1) ∧
    (k + 3 = n → IsSquare (-((n : F) * ((OLHDist.colN n : ℤ) : F) ^ k)) →
      RR h (n : F) ((OLHDist.colN n : ℤ) : F) k = 1) := by
  have key := hasse_condition_vectors hs (design_ortho (F := F) hd hn) (colN_ne_zero hn) dot_one_one
    (design_lens hd)
  rw [colsv_length] at key
  exact key

/-- A design with `n ≥ 2` runs has at most `n - 1` columns. -/
theorem cols_lt_runs {n k : ℕ} {rows : List (List Int)} (hd : OLH.IsOLH n k rows) (hn : 2 ≤ n) :
    k + 1 ≤ n := by
  have h1 := ortho_length_le (one_isSymbol ℚ) (dotB_isSymBil n) (stdB_ortho n)
    (design_ortho (F := ℚ) hd hn) (fun x _ => mem_lspan_stdB x)
  rw [List.length_cons, colsv_length, stdB_length] at h1
  exact h1

/-- **Proposition 5.** -/
theorem hasse_condition {n k : ℕ} {rows : List (List Int)} (hd : OLH.IsOLH n k rows) (hn : 2 ≤ n) :
    (k + 1 = n → IsSquare ((n : ℚ) * ((OLHDist.colN n : ℤ) : ℚ) ^ k)) ∧
    ∀ (p : ℕ) [Fact p.Prime],
      (k + 1 = n → Rp p n k = 1) ∧
      (k + 2 = n → Rp p n k = 1) ∧
      (k + 3 = n → IsSquare (-((n : ℚ_[p]) * ((OLHDist.colN n : ℤ) : ℚ_[p]) ^ k)) →
        Rp p n k = 1) := by
  refine ⟨fun hk => ((hasse_condition_symbol (one_isSymbol ℚ) hd hn).1 hk).1, ?_⟩
  intro p _
  have key := hasse_condition_symbol (hilb_isSymbol p) hd hn
  exact ⟨fun hk => (key.1 hk).2, key.2.1, key.2.2⟩

end OLHForms
