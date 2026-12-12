import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Rat.Lemmas
import OLH.Entries
import Theorem1.Saturated
import Theorem1.FourDividesN

/-!
# At most `n − 1` columns, and `n − 1` columns for odd `n`

`cols_lt_runs`: a design with `n ≥ 2` runs has at most `n − 1` columns.  With `n` columns the square
matrix `M` of the design has `Mᵀ M = S · 1`, so `det M ≠ 0`; but the all-ones vector times `M` is zero,
because every column sums to zero.

If an orthogonal Latin hypercube with an odd number `n` of runs and `n − 1` columns exists, then `n` is
a perfect square (`saturated_square_det`).  The columns and the all-ones vector are the columns of an
`n × n` integer matrix `M` with `Mᵀ M = diag(S, …, S, n)`, so `(det M)² = S^(n−1) n`, and `n − 1` is
even.

`saturated_only_odd_square` is the row `k ≥ n − 1` of the table for odd `n` (`OddBounds.lean`): a design with `n ≥ 3` runs and
`n − 1` columns exists only if `n` is an odd perfect square that is not divisible by 3.  It also uses
`le_one_of_two_mod_four` (no two orthogonal columns for `n ≡ 2 (mod 4)`) and
`no_saturated_of_four_dvd` of `Theorem1/FourDividesN.lean` and `no_saturated_of_three_dvd` of
`Theorem1/Saturated.lean`.
-/

open Finset

namespace OLHDist

/-- The square matrix of a design with `k + 1` runs and `k` columns: the columns of the design and the
all-ones vector. -/
def satMatrix (k : ℕ) (rows : List (List ℤ)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j => if (j : ℕ) < k then ent rows i j else 1

/-- `Mᵀ M = diag(S, …, S, n)`. -/
theorem satMatrix_gram {k : ℕ} {rows : List (List ℤ)} (h : OLH.IsOLH (k + 1) k rows) :
    (satMatrix k rows).transpose * satMatrix k rows
      = Matrix.diagonal (fun j : Fin (k + 1) => if (j : ℕ) < k then colN (k + 1) else ((k + 1 : ℕ) : ℤ)) := by
  have horth := olh_orth h
  have hsum := olh_sum h
  ext j j'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have e : ∀ i : Fin (k + 1), (satMatrix k rows).transpose j i * satMatrix k rows i j'
      = (fun i : ℕ => (if (j : ℕ) < k then ent rows i j else 1)
          * (if (j' : ℕ) < k then ent rows i j' else 1)) i := fun i => rfl
  rw [Finset.sum_congr rfl (fun i _ => e i), Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (if (j : ℕ) < k then ent rows i j else 1)
      * (if (j' : ℕ) < k then ent rows i j' else 1)) (k + 1)]
  by_cases hj : (j : ℕ) < k <;> by_cases hj' : (j' : ℕ) < k
  · simp only [hj, hj', ite_true]
    rw [horth j (mem_range.mpr hj) j' (mem_range.mpr hj')]
    by_cases e : j = j'
    · subst e; simp
    · have e' : (j : ℕ) ≠ j' := fun h => e (Fin.ext h)
      simp [e, e']
  · simp only [hj, hj', ite_true, ite_false, mul_one]
    rw [hsum j (mem_range.mpr hj)]
    have e : j ≠ j' := by rintro rfl; exact hj' hj
    simp [e]
  · simp only [hj, hj', ite_true, ite_false, one_mul]
    rw [hsum j' (mem_range.mpr hj')]
    have e : j ≠ j' := by rintro rfl; exact hj hj'
    simp [e]
  · have e : j = j' := Fin.ext (by have := j.isLt; have := j'.isLt; omega)
    subst e
    simp [hj]

/-- `(det M)² = S^(n−1) n`. -/
theorem satMatrix_det {k : ℕ} {rows : List (List ℤ)} (h : OLH.IsOLH (k + 1) k rows) :
    (satMatrix k rows).det * (satMatrix k rows).det = colN (k + 1) ^ k * ((k + 1 : ℕ) : ℤ) := by
  have h1 := congrArg Matrix.det (satMatrix_gram h)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_castSucc] at h1
  rw [h1]
  simp

/-- **`n − 1` columns, odd run sizes.** An OLH(n, n - 1) with `n` odd exists only if
`n` is a perfect square. -/
theorem saturated_square_det {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 1) rows) : ∃ m : ℕ, n = m * m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  have h' : OLH.IsOLH (2 * t + 1) (2 * t) rows := h
  have hdet := satMatrix_det h'
  have hS : (colN (2 * t + 1) : ℚ) ≠ 0 := by
    have := colN_pos (2 * t + 1) (by omega)
    exact_mod_cast this.ne'
  have hq : IsSquare (((2 * t + 1 : ℕ) : ℚ)) := by
    refine ⟨((satMatrix (2 * t) rows).det : ℚ) / (colN (2 * t + 1) : ℚ) ^ t, ?_⟩
    have hdq : ((satMatrix (2 * t) rows).det : ℚ) * ((satMatrix (2 * t) rows).det : ℚ)
        = (colN (2 * t + 1) : ℚ) ^ (2 * t) * ((2 * t + 1 : ℕ) : ℚ) := by exact_mod_cast hdet
    rw [div_mul_div_comm, hdq, eq_div_iff (mul_ne_zero (pow_ne_zero t hS) (pow_ne_zero t hS))]
    ring
  obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp hq
  exact ⟨m, hm⟩

/-- The square matrix of the first `n` columns of a design with `n` runs. -/
def colMatrix (n : ℕ) (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ent rows i j

end OLHDist

namespace OLHForms

open OLHDist

/-- A design with `n ≥ 2` runs has at most `n - 1` columns. -/
theorem cols_lt_runs {n k : ℕ} {rows : List (List Int)} (hd : OLH.IsOLH n k rows) (hn : 2 ≤ n) :
    k + 1 ≤ n := by
  by_contra hk
  obtain ⟨D, hD⟩ := OLH.exists_fewer (show n ≤ k by omega) ⟨rows, hd⟩
  have horth := olh_orth hD
  have hsum := olh_sum hD
  have hS := colN_pos n hn
  have hgram : (colMatrix n D).transpose * colMatrix n D = Matrix.diagonal (fun _ => colN n) := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have e : ∀ i : Fin n, (colMatrix n D).transpose j i * colMatrix n D i j'
        = (fun i : ℕ => ent D i j * ent D i j') i := fun i => rfl
    rw [Finset.sum_congr rfl (fun i _ => e i),
      Fin.sum_univ_eq_sum_range (fun i : ℕ => ent D i j * ent D i j') n,
      horth j (mem_range.mpr j.isLt) j' (mem_range.mpr j'.isLt)]
    by_cases e : j = j'
    · subst e; simp
    · have e' : (j : ℕ) ≠ j' := fun h => e (Fin.ext h)
      simp [e, e']
  have hdet : (colMatrix n D).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_transpose, h0, Matrix.det_diagonal, Finset.prod_const,
      mul_zero] at h1
    exact pow_ne_zero _ hS.ne' h1.symm
  have hv : Matrix.vecMul (fun _ : Fin n => (1 : ℤ)) (colMatrix n D) = 0 := by
    ext j
    have e : ∀ i : Fin n, (1 : ℤ) * colMatrix n D i j = (fun i : ℕ => ent D i j) i :=
      fun i => one_mul _
    show ∑ i : Fin n, (1 : ℤ) * colMatrix n D i j = 0
    rw [Finset.sum_congr rfl (fun i _ => e i), Fin.sum_univ_eq_sum_range (fun i : ℕ => ent D i j) n,
      hsum j (mem_range.mpr j.isLt)]
  have h0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  have h1 := congrFun h0 ⟨0, by omega⟩
  exact one_ne_zero h1

end OLHForms

namespace OLHForms

/-- For `n ≡ 2 (mod 4)` no two columns are orthogonal: a design has at most one column. -/
theorem le_one_of_two_mod_four {n k : ℕ} {rows : List (List Int)} (h : OLH.IsOLH n k rows)
    (h4 : n % 4 = 2) : k ≤ 1 := by
  by_contra hk
  have h0k : 0 < k := by omega
  have h1k : 1 < k := by omega
  have horth := OLHDist.olh_orth h 0 (Finset.mem_range.mpr h0k) 1 (Finset.mem_range.mpr h1k)
  rw [ite_eq_right (by norm_num)] at horth
  have hs0 := OLHDist.olh_sum h 0 (Finset.mem_range.mpr h0k)
  have hs1 := OLHDist.olh_sum h 1 (Finset.mem_range.mpr h1k)
  -- every entry is odd
  have hodd : ∀ l, l < k → ∀ i ∈ Finset.range n, ∃ c : ℤ, OLHDist.ent rows i l = 2 * c + 1 := by
    intro l hl i hi
    obtain ⟨hlen, _, hperm, _⟩ := h
    have hmem : OLHDist.ent rows i l ∈ OLH.col rows l := by
      rw [OLHDist.col_eq rows n hlen l]
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩
    have hmem2 := (hperm l hl).mem_iff.mp hmem
    rw [OLHDist.levels_eq] at hmem2
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem2
    exact ⟨(j : ℤ) - (n : ℤ) / 2, by rw [← hj]; omega⟩
  -- `x y = (x - 1)(y - 1) + x + y - 1`, summed over the runs
  have key : ∑ i ∈ Finset.range n, OLHDist.ent rows i 0 * OLHDist.ent rows i 1
      = ∑ i ∈ Finset.range n, (OLHDist.ent rows i 0 - 1) * (OLHDist.ent rows i 1 - 1)
        + ∑ i ∈ Finset.range n, OLHDist.ent rows i 0
        + ∑ i ∈ Finset.range n, OLHDist.ent rows i 1 - ∑ _i ∈ Finset.range n, (1 : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hdvd : (4 : ℤ) ∣
      ∑ i ∈ Finset.range n, (OLHDist.ent rows i 0 - 1) * (OLHDist.ent rows i 1 - 1) := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨c, hc⟩ := hodd 0 h0k i hi
    obtain ⟨d, hd⟩ := hodd 1 h1k i hi
    exact ⟨c * d, by rw [hc, hd]; ring⟩
  obtain ⟨A, hA⟩ := hdvd
  rw [horth, hA, hs0, hs1, Finset.sum_const, Finset.card_range] at key
  simp only [nsmul_eq_mul, mul_one] at key
  omega

/-- **`n − 1` columns.** An OLH(n, n - 1) with `n ≥ 3` exists only if `n` is an odd
perfect square that is not divisible by 3. -/
theorem saturated_only_odd_square {n : ℕ} (hn : 3 ≤ n) (rows : List (List Int))
    (h : OLH.IsOLH n (n - 1) rows) : n % 2 = 1 ∧ n % 3 ≠ 0 ∧ ∃ m : ℕ, n = m * m := by
  have h3 : n % 3 ≠ 0 := fun h3 => OLH.no_saturated_of_three_dvd n (by omega) h3 rows h
  have h2 : n % 2 = 1 := by
    by_contra hcon
    have h4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
    rcases h4 with h4 | h4
    · exact OLHCancel.no_saturated_of_four_dvd (by omega) h4 h
    · have := le_one_of_two_mod_four h h4
      omega
  exact ⟨h2, h3, OLHDist.saturated_square_det hn h2 rows h⟩

end OLHForms
