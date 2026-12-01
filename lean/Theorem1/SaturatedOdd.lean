import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Lemmas
import OLH.Entries

/-!
# Theorem 1 (b): `n − 1` columns for odd `n`

If an orthogonal Latin hypercube with an odd number `n` of runs and `n − 1` columns exists, then `n` is
a perfect square (`saturated_square_det`).  The columns and the all-ones vector are the columns of an
`n × n` integer matrix `M` with `Mᵀ M = diag(S, …, S, n)`, so `(det M)² = S^(n−1) n`, and `n − 1` is
even.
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

/-- **Theorem 1 (b), `n − 1` columns, odd run sizes.** An OLH(n, n - 1) with `n` odd exists only if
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

end OLHDist
