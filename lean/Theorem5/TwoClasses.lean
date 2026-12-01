import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Theorem5.Converse

/-!
# Designs with `n − 2` columns have two classes (not in the paper)

Let `n` be even and not divisible by 3, and let `A = (n² − 1)/3` be squarefree.  Then the runs of every
orthogonal Latin hypercube with `n` runs and `n − 2` columns split into two halves on which every
column sums to zero (`two_classes_olh`), so the design attains the bound of Theorem 5
(`two_classes_far`).

The proof uses only that the entries are odd, that the columns are mutually orthogonal with squared
length `n A` and sum zero, that the number `k = n − 2` of columns is even, and that `A` is odd and
squarefree (`signs_of_squarefree`).

1. There is a non-zero integer vector `w` orthogonal to the columns and to the all-ones vector
   (`exists_kernel`).  Put `W = Σ w_i²`.
2. The square array `N` with the columns of the design, the all-ones column and `w` has `Nᵀ N`
   diagonal (`NN_gram`), so `N (Nᵀ N)⁻¹ Nᵀ = 1`.  Its diagonal says `W t_i = n A w_i²`, where
   `t_i = (n − 1) A − |x_i|²` and `x_i` is the run `i` (`wN_mul_tt`).
3. `(det N)² = (n A)^k n W` (`NN_det_sq`).  As `k` is even, `n W` is a rational square, and so is
   `A t_i`; it is an integer, so it is a perfect square (`isSquare_A_tt`).
4. `A` is squarefree, so `A` divides `t_i`.  The entries are odd, `k` is even and `A` is odd, so `t_i`
   is odd (`tt_odd`); it is not negative by step 2, so `t_i ≥ A`.
5. The `t_i` sum to `n A` (`sum_tt`).  Hence `t_i = A` for every run (`tt_eq`), all `w_i²` are equal
   (`wN_eq`), and the signs of the `w_i` give the two halves.
-/

open Finset

namespace OLHDist

section square

variable (k : ℕ) (x : ℕ → ℕ → ℤ)

/-- Column `c` of the square array: the `k` columns of `x`, then the all-ones column, then `w`. -/
def cf (w : ℕ → ℤ) (i c : ℕ) : ℤ := if c < k then x i c else if c = k then 1 else w i

theorem cf_lt (w : ℕ → ℤ) (i : ℕ) {c : ℕ} (h : c < k) : cf k x w i c = x i c := by
  simp [cf, h]

theorem cf_k (w : ℕ → ℤ) (i : ℕ) : cf k x w i k = 1 := by
  simp [cf]

theorem cf_last (w : ℕ → ℤ) (i : ℕ) : cf k x w i (k + 1) = w i := by
  simp [cf]

/-- A non-zero integer vector that is orthogonal to the `k` columns and to the all-ones vector. -/
theorem exists_kernel :
    ∃ w : ℕ → ℤ, (∃ i ∈ range (k + 2), w i ≠ 0) ∧ ∑ i ∈ range (k + 2), w i = 0 ∧
      ∀ l ∈ range k, ∑ i ∈ range (k + 2), w i * x i l = 0 := by
  classical
  let P : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
    Matrix.of fun j i => cf k x (fun _ => 0) i j
  have hdet : P.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last (k + 1))
    intro i
    simp [P, cf]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : ℕ → ℤ := fun i => if h : i < k + 2 then v ⟨i, h⟩ else 0
  have hw : ∀ i : Fin (k + 2), w i = v i := fun i => by simp [w]
  have hrow : ∀ c, c < k + 2 → ∑ i ∈ range (k + 2), cf k x (fun _ => 0) i c * w i = 0 := by
    intro c hc
    have h := congrFun hv ⟨c, hc⟩
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Pi.zero_apply] at h
    rw [← Fin.sum_univ_eq_sum_range (fun i => cf k x (fun _ => 0) i c * w i) (k + 2)]
    simpa [hw] using h
  refine ⟨w, ?_, ?_, ?_⟩
  · by_contra hcon
    apply hv0
    funext i
    by_contra hi
    exact hcon ⟨i, mem_range.mpr i.isLt, by rw [hw]; exact hi⟩
  · have h := hrow k (by omega)
    simpa [cf_k] using h
  · intro l hl
    have h := hrow l (by have := mem_range.mp hl; omega)
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [cf_lt k x _ i (mem_range.mp hl)]; ring

variable (S : ℤ) (w : ℕ → ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then S else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0)
variable (hw0 : ∑ i ∈ range (k + 2), w i = 0)
variable (hwx : ∀ l ∈ range k, ∑ i ∈ range (k + 2), w i * x i l = 0)

/-- The squared length of `w`. -/
def wN : ℤ := ∑ i ∈ range (k + 2), w i * w i

/-- The squared lengths of the columns of the square array. -/
def dd (c : ℕ) : ℤ := if c < k then S else if c = k then (k : ℤ) + 2 else wN k w

include horth hsum hw0 hwx in
/-- The columns of the square array are mutually orthogonal. -/
theorem cf_gram (c c' : ℕ) (hc : c < k + 2) (hc' : c' < k + 2) :
    ∑ i ∈ range (k + 2), cf k x w i c * cf k x w i c' = if c = c' then dd k S w c else 0 := by
  have h3 : ∀ c, c < k + 2 → c < k ∨ c = k ∨ c = k + 1 := fun c h => by omega
  rcases h3 c hc with h | h | h <;> rcases h3 c' hc' with h' | h' | h'
  · rw [Finset.sum_congr rfl fun i _ => by rw [cf_lt k x w i h, cf_lt k x w i h'],
      horth c (mem_range.mpr h) c' (mem_range.mpr h')]
    simp [dd, h]
  · subst c'
    rw [Finset.sum_congr rfl fun i _ => by rw [cf_lt k x w i h, cf_k, mul_one],
      hsum c (mem_range.mpr h), ite_eq_right (by omega)]
  · subst c'
    rw [Finset.sum_congr rfl fun i _ => by rw [cf_lt k x w i h, cf_last, mul_comm],
      hwx c (mem_range.mpr h), ite_eq_right (by omega)]
  · subst c
    rw [Finset.sum_congr rfl fun i _ => by rw [cf_lt k x w i h', cf_k, one_mul],
      hsum c' (mem_range.mpr h'), ite_eq_right (by omega)]
  · subst c; subst c'
    rw [Finset.sum_congr rfl fun i _ => by rw [cf_k, mul_one], ite_eq_left rfl]
    simp [dd]
  · subst c; subst c'
    rw [Finset.sum_congr rfl fun i _ => by rw [cf_k, cf_last, one_mul], hw0,
      ite_eq_right (by omega)]
  · subst c
    rw [Finset.sum_congr rfl fun i _ => by rw [cf_lt k x w i h', cf_last],
      hwx c' (mem_range.mpr h'), ite_eq_right (by omega)]
  · subst c; subst c'
    rw [Finset.sum_congr rfl fun i _ => by rw [cf_k, cf_last, mul_one], hw0,
      ite_eq_right (by omega)]
  · subst c; subst c'
    rw [Finset.sum_congr rfl fun i _ => by rw [cf_last], ite_eq_left rfl]
    simp [dd, wN]

/-- The square array as a matrix. -/
def NN : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := Matrix.of fun i j => cf k x w i j

include horth hsum hw0 hwx in
theorem NN_gram :
    (NN k x w).transpose * NN k x w = Matrix.diagonal (fun j : Fin (k + 2) => dd k S w j) := by
  ext j j'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, NN, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => cf k x w i j * cf k x w i j') (k + 2),
    cf_gram k x S w horth hsum hw0 hwx j j' j.isLt j'.isLt]
  simp only [Fin.ext_iff]

theorem prod_dd : ∏ c ∈ range (k + 2), dd k S w c = S ^ k * ((k : ℤ) + 2) * wN k w := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_congr rfl (fun c hc => by simp [dd, mem_range.mp hc] : ∀ c ∈ range k, dd k S w c = S)]
  simp [dd]

include horth hsum hw0 hwx in
/-- The determinant of the square array: its square is the product of the squared lengths. -/
theorem NN_det_sq : (NN k x w).det ^ 2 = S ^ k * ((k : ℤ) + 2) * wN k w := by
  have h := congrArg Matrix.det (NN_gram k x S w horth hsum hw0 hwx)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun c => dd k S w c) (k + 2), prod_dd] at h
  rw [← h]; ring

/-- The square array over the rational numbers. -/
def NQ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℚ := Matrix.of fun i j => ((cf k x w i j : ℤ) : ℚ)

include horth hsum hw0 hwx in
theorem NQ_gram :
    (NQ k x w).transpose * NQ k x w
      = Matrix.diagonal (fun j : Fin (k + 2) => ((dd k S w j : ℤ) : ℚ)) := by
  ext j j'
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, NQ, Matrix.of_apply]
  have h := cf_gram k x S w horth hsum hw0 hwx j j' j.isLt j'.isLt
  rw [← Fin.sum_univ_eq_sum_range (fun i => cf k x w i j * cf k x w i j') (k + 2)] at h
  have h' : (∑ i : Fin (k + 2), ((cf k x w i j : ℤ) : ℚ) * ((cf k x w i j' : ℤ) : ℚ))
      = (((if (j : ℕ) = j' then dd k S w j else 0 : ℤ)) : ℚ) := by
    rw [← h]; push_cast; rfl
  rw [h']
  by_cases e : j = j'
  · subst e; simp
  · have e' : (j : ℕ) ≠ j' := fun h => e (Fin.ext h)
    simp [e, e']

include horth hsum hw0 hwx in
/-- **The resolution of the identity, on the diagonal.**  For every row `i`,
`|x_i|²/S + 1/n + w_i²/|w|² = 1`; here without denominators. -/
theorem row_identity (hS : S ≠ 0) (hW : wN k w ≠ 0) (i : ℕ) (hi : i < k + 2) :
    wN k w * ((k : ℤ) + 2) * (∑ l ∈ range k, x i l * x i l) + S * wN k w
      + S * ((k : ℤ) + 2) * (w i * w i) = S * ((k : ℤ) + 2) * wN k w := by
  classical
  have hk2 : ((k : ℤ) + 2) ≠ 0 := by positivity
  have hdd : ∀ j : Fin (k + 2), ((dd k S w j : ℤ) : ℚ) ≠ 0 := by
    intro j
    have : dd k S w j ≠ 0 := by
      unfold dd; split_ifs
      · exact hS
      · exact hk2
      · exact hW
    exact_mod_cast this
  have h2 : (Matrix.diagonal (fun j : Fin (k + 2) => ((dd k S w j : ℤ) : ℚ)⁻¹)
      * (NQ k x w).transpose) * NQ k x w = 1 := by
    rw [Matrix.mul_assoc, NQ_gram k x S w horth hsum hw0 hwx, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (hdd j)
  have h3 := mul_eq_one_comm.mp h2
  have h4 := congrFun (congrFun h3 ⟨i, hi⟩) ⟨i, hi⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h4
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, NQ, Matrix.of_apply] at h4
  rw [Fin.sum_univ_eq_sum_range (fun c => ((cf k x w i c : ℤ) : ℚ)
      * ((((dd k S w c : ℤ) : ℚ))⁻¹ * ((cf k x w i c : ℤ) : ℚ))) (k + 2),
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_congr rfl (fun c hc => by
      rw [cf_lt k x w i (mem_range.mp hc)]; simp [dd, mem_range.mp hc]; ring :
      ∀ c ∈ range k, ((cf k x w i c : ℤ) : ℚ) * ((((dd k S w c : ℤ) : ℚ))⁻¹
        * ((cf k x w i c : ℤ) : ℚ)) = (S : ℚ)⁻¹ * ((x i c : ℚ) * (x i c : ℚ))),
    ← Finset.mul_sum, cf_k, cf_last] at h4
  have hd1 : dd k S w k = (k : ℤ) + 2 := by simp [dd]
  have hd2 : dd k S w (k + 1) = wN k w := by simp [dd]
  rw [hd1, hd2] at h4
  have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast hS
  have hWq : ((wN k w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hW
  have hkq : (((k : ℤ) + 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hk2
  have key : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * (∑ l ∈ range k, (x i l : ℚ) * (x i l : ℚ))
      + (S : ℚ) * ((wN k w : ℤ) : ℚ) + (S : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((w i : ℚ) * (w i : ℚ))
      = (S : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((wN k w : ℤ) : ℚ) := by
    have e : (∑ l ∈ range k, (x i l : ℚ) * (x i l : ℚ)) = ∑ l ∈ range k, (x i l : ℚ) ^ 2 :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    field_simp at h4
    push_cast at h4 ⊢
    linarith
  exact_mod_cast key

end square

/-! ## The arithmetic -/

theorem isSquare_of_sq_mul {d y c : ℤ} (hd : d ≠ 0) (h : d ^ 2 * y = c ^ 2) : IsSquare y := by
  have hdvd : d ^ 2 ∣ c ^ 2 := ⟨y, h.symm⟩
  obtain ⟨e, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
  refine ⟨e, ?_⟩
  have h2 : d ^ 2 * y = d ^ 2 * (e * e) := by rw [h]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hd) h2

section core

variable (k : ℕ) (x : ℕ → ℕ → ℤ) (A : ℤ) (w : ℕ → ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then ((k : ℤ) + 2) * A else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0)
variable (hw0 : ∑ i ∈ range (k + 2), w i = 0)
variable (hwx : ∀ l ∈ range k, ∑ i ∈ range (k + 2), w i * x i l = 0)

/-- `S - S/n` minus the squared length of row `i`, where `S = n A` and `n = k + 2`. -/
def tt (i : ℕ) : ℤ := ((k : ℤ) + 1) * A - ∑ l ∈ range k, x i l * x i l

include horth hsum hw0 hwx in
theorem wN_mul_tt (hA : A ≠ 0) (hW : wN k w ≠ 0) (i : ℕ) (hi : i < k + 2) :
    wN k w * tt k x A i = ((k : ℤ) + 2) * A * (w i * w i) := by
  have hk2 : ((k : ℤ) + 2) ≠ 0 := by positivity
  have h := row_identity k x (((k : ℤ) + 2) * A) w horth hsum hw0 hwx (mul_ne_zero hk2 hA) hW i hi
  apply mul_left_cancel₀ hk2
  unfold tt
  linear_combination (-1 : ℤ) * h

include horth in
theorem sum_tt : ∑ i ∈ range (k + 2), tt k x A i = ((k : ℤ) + 2) * A := by
  have h := B_trace (k + 2) k x (((k : ℤ) + 2) * A) horth
  unfold B at h
  unfold tt
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, card_range]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem tt_odd (hk : k % 2 = 0) (hA : A % 2 = 1) (i : ℕ)
    (hodd : ∀ l ∈ range k, x i l % 2 = 1) : tt k x A i % 2 = 1 := by
  have h1 : (2 : ℤ) ∣ ∑ l ∈ range k, (x i l * x i l - 1) := by
    apply Finset.dvd_sum
    intro l hl
    have h := hodd l hl
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x i l = 2 * m + 1 := ⟨x i l / 2, by omega⟩
    exact ⟨2 * m * m + 2 * m, by rw [hm]; ring⟩
  obtain ⟨c, hc⟩ := h1
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_range] at hc
  simp only [nsmul_eq_mul, mul_one] at hc
  obtain ⟨a, ha⟩ : ∃ a : ℤ, A = 2 * a + 1 := ⟨A / 2, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h : ℤ, (k : ℤ) = 2 * h := ⟨(k : ℤ) / 2, by omega⟩
  unfold tt
  have e : ((k : ℤ) + 1) * A - ∑ l ∈ range k, x i l * x i l
      = 2 * (2 * h * a + h + a - c - h) + 1 := by
    have : ∑ l ∈ range k, x i l * x i l = 2 * c + (k : ℤ) := by linarith
    rw [this, ha, hh]; ring
  rw [e]; omega

include horth hsum hw0 hwx in
/-- `A t_i` is a perfect square: the determinant of the square array is an integer. -/
theorem isSquare_A_tt (hk : k % 2 = 0) (hA : A ≠ 0) (hW : wN k w ≠ 0) (i : ℕ) (hi : i < k + 2) :
    IsSquare (A * tt k x A i) := by
  obtain ⟨h, hh⟩ : ∃ h, k = 2 * h := ⟨k / 2, by omega⟩
  have hD := NN_det_sq k x (((k : ℤ) + 2) * A) w horth hsum hw0 hwx
  have hWt := wN_mul_tt k x A w horth hsum hw0 hwx hA hW i hi
  have hk2 : ((k : ℤ) + 2) ≠ 0 := by positivity
  have hp' : ∀ T : ℤ, T ^ k = (T ^ h) ^ 2 := fun T => by rw [hh, pow_mul']
  have hp := hp' (((k : ℤ) + 2) * A)
  have hD0 : (NN k x w).det ≠ 0 := by
    intro h0
    rw [h0] at hD
    have hne : (((k : ℤ) + 2) * A) ^ k * ((k : ℤ) + 2) * wN k w ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hk2 hA)) hk2) hW
    exact hne (by rw [← hD]; ring)
  apply isSquare_of_sq_mul hD0 (c := (((k : ℤ) + 2) * A) ^ h * (((k : ℤ) + 2) * A) * w i)
  rw [hD, hp]
  linear_combination ((((k : ℤ) + 2) * A) ^ h) ^ 2 * (((k : ℤ) + 2) * A) * hWt

include horth hsum hw0 hwx in
/-- Every `t_i` equals `A`. -/
theorem tt_eq (hk : k % 2 = 0) (hApos : 0 < A) (hAodd : A % 2 = 1) (hsf : Squarefree A)
    (hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, x i l % 2 = 1) (hW : wN k w ≠ 0) :
    ∀ i ∈ range (k + 2), tt k x A i = A := by
  have hA : A ≠ 0 := ne_of_gt hApos
  have hge : ∀ i ∈ range (k + 2), 0 ≤ tt k x A i - A := by
    intro i hi
    have hsq := isSquare_A_tt k x A w horth hsum hw0 hwx hk hA hW i (mem_range.mp hi)
    have hdvd : A ∣ tt k x A i := hsf.dvd_of_isSquare_mul hsq
    have hne : tt k x A i ≠ 0 := by
      have h1 := tt_odd k x A hk hAodd i (hodd i hi)
      intro h0
      rw [h0] at h1
      omega
    have hnn : 0 ≤ A * tt k x A i := hsq.nonneg
    have hpos : 0 < tt k x A i := by
      rcases lt_trichotomy (tt k x A i) 0 with h | h | h
      · nlinarith
      · exact absurd h hne
      · exact h
    have := Int.le_of_dvd hpos hdvd
    linarith
  have hsum0 : ∑ i ∈ range (k + 2), (tt k x A i - A) = 0 := by
    rw [Finset.sum_sub_distrib, sum_tt k x A horth, Finset.sum_const, card_range]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  intro i hi
  have := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum0 i hi
  linarith

include horth hsum hw0 hwx in
/-- All entries of `w` have the same square. -/
theorem wN_eq (hk : k % 2 = 0) (hApos : 0 < A) (hAodd : A % 2 = 1) (hsf : Squarefree A)
    (hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, x i l % 2 = 1) (hW : wN k w ≠ 0) :
    ∀ i ∈ range (k + 2), wN k w = ((k : ℤ) + 2) * (w i * w i) := by
  intro i hi
  have hA : A ≠ 0 := ne_of_gt hApos
  have h := wN_mul_tt k x A w horth hsum hw0 hwx hA hW i (mem_range.mp hi)
  rw [tt_eq k x A w horth hsum hw0 hwx hk hApos hAodd hsf hodd hW i hi] at h
  apply mul_right_cancel₀ hA
  linarith

end core

section main

variable (k : ℕ) (x : ℕ → ℕ → ℤ) (A : ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then ((k : ℤ) + 2) * A else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0)

include horth hsum in
/-- **Two classes, for an integer array.**  Let `x` have `n = k + 2` rows and `k` columns, with `k`
even, all entries odd, the columns mutually orthogonal with squared length `n A` and sum zero, and let
`A` be odd and squarefree.  Then there are signs `e i = ±1`, half of each, such that every column
sums to zero against `e`, and every row has squared length `k A`. -/
theorem signs_of_squarefree (hk : k % 2 = 0) (hApos : 0 < A) (hAodd : A % 2 = 1)
    (hsf : Squarefree A) (hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, x i l % 2 = 1) :
    ∃ e : ℕ → ℤ, (∀ i ∈ range (k + 2), e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range (k + 2), e i = 0 ∧
      (∀ l ∈ range k, ∑ i ∈ range (k + 2), e i * x i l = 0) ∧
      ∀ i ∈ range (k + 2), ∑ l ∈ range k, x i l * x i l = (k : ℤ) * A := by
  obtain ⟨w, ⟨j, hj, hwj⟩, hw0, hwx⟩ := exists_kernel k x
  have hWpos : 0 < wN k w := by
    unfold wN
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (w i)) ⟨j, hj, mul_self_pos.mpr hwj⟩
  have hW : wN k w ≠ 0 := ne_of_gt hWpos
  have hWeq := wN_eq k x A w horth hsum hw0 hwx hk hApos hAodd hsf hodd hW
  have h0 : (0 : ℕ) ∈ range (k + 2) := mem_range.mpr (by omega)
  have hk2 : ((k : ℤ) + 2) ≠ 0 := by positivity
  have hc0 : w 0 ≠ 0 := by
    intro h
    have := hWeq 0 h0
    rw [h] at this
    simp at this
    exact hW this
  have hsq : ∀ i ∈ range (k + 2), w i * w i = w 0 * w 0 := by
    intro i hi
    apply mul_left_cancel₀ hk2
    rw [← hWeq i hi, ← hWeq 0 h0]
  have hwe : ∀ i ∈ range (k + 2), w i = w 0 * (if w i = w 0 then 1 else -1) := by
    intro i hi
    rcases mul_self_eq_mul_self_iff.mp (hsq i hi) with h | h
    · simp [h]
    · simp [h]
  refine ⟨fun i => if w i = w 0 then 1 else -1, ?_, ?_, ?_, ?_⟩
  · intro i _
    by_cases h : w i = w 0 <;> simp [h]
  · apply mul_left_cancel₀ hc0
    rw [Finset.mul_sum, mul_zero, ← hw0]
    exact Finset.sum_congr rfl fun i hi => (hwe i hi).symm
  · intro l hl
    apply mul_left_cancel₀ hc0
    rw [Finset.mul_sum, mul_zero, ← hwx l hl]
    exact Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, ← hwe i hi]
  · intro i hi
    have ht := tt_eq k x A w horth hsum hw0 hwx hk hApos hAodd hsf hodd hW i hi
    unfold tt at ht
    linarith

end main

/-! ## From the signs to the two classes -/

section classes

variable (n : ℕ) (e : ℕ → ℤ)

/-- The class of a row: 0 for the sign `+1` and 1 for the sign `-1`. -/
def grpOf (i : ℕ) : ℕ := if e i = 1 then 0 else 1

theorem two_mul_ite (he : ∀ i ∈ range n, e i = 1 ∨ e i = -1) (i j : ℕ) (hi : i ∈ range n)
    (hj : j ∈ range n) (a : ℤ) :
    2 * (if grpOf e j = grpOf e i then a else 0) = (1 + e i * e j) * a := by
  unfold grpOf
  rcases he i hi with h | h <;> rcases he j hj with h' | h' <;> simp [h, h']

theorem grp_size (he : ∀ i ∈ range n, e i = 1 ∨ e i = -1) (h0 : ∑ i ∈ range n, e i = 0)
    (s : ℕ) (hs : 2 * s = n) :
    ∀ i ∈ range n, ∑ j ∈ range n, (if grpOf e j = grpOf e i then (1 : ℤ) else 0) = s := by
  intro i hi
  have h2 : 2 * ∑ j ∈ range n, (if grpOf e j = grpOf e i then (1 : ℤ) else 0) = n := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j hj => two_mul_ite n e he i j hi hj 1)]
    simp only [mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, h0, Finset.sum_const, card_range]
    simp
  have h3 : (n : ℤ) = 2 * s := by exact_mod_cast hs.symm
  linarith

theorem grp_sum (he : ∀ i ∈ range n, e i = 1 ∨ e i = -1) (y : ℕ → ℤ)
    (hy : ∑ j ∈ range n, y j = 0) (hey : ∑ j ∈ range n, e j * y j = 0) :
    ∀ i ∈ range n, ∑ j ∈ range n, (if grpOf e j = grpOf e i then y j else 0) = 0 := by
  intro i hi
  have h2 : 2 * ∑ j ∈ range n, (if grpOf e j = grpOf e i then y j else 0) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j hj => two_mul_ite n e he i j hi hj (y j))]
    have e1 : ∀ j, (1 + e i * e j) * y j = y j + e i * (e j * y j) := fun j => by ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, hy, hey]
    simp
  linarith

end classes

/-! ## Orthogonal Latin hypercubes with `n - 2` columns -/

/-- **Two classes.**  Let `n ≥ 4` be even and not divisible by 3, and let `(n² − 1)/3` be squarefree.
Then the runs of every orthogonal Latin hypercube with `n` runs and `n − 2` columns carry signs
`e i = ±1`, half of each, such that

* every column sums to zero against the signs, so it sums to zero on the runs of either sign;
* every run has squared length `(n − 2)(n² − 1)/3`;
* two runs with the same sign are at squared distance `2S` and have inner product `−2(n² − 1)/3`;
* two runs with different signs are at squared distance `2S(n − 2)/n` and are orthogonal.

Here `S = n(n² − 1)/3` is the squared length of a column. -/
theorem two_classes_olh {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : OLH.IsOLH n (n - 2) rows) :
    ∃ e : ℕ → ℤ, (∀ i, i < n → e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range n, e i = 0 ∧
      (∀ l, l < n - 2 → ∑ i ∈ range n, e i * ent rows i l = 0) ∧
      (∀ i, i < n →
        3 * ∑ l ∈ range (n - 2), ent rows i l * ent rows i l = ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 1)) ∧
      ∀ i j, i < n → j < n → i ≠ j →
        (e i = e j →
          3 * OLH.sqdist (rows.getD i []) (rows.getD j []) = 2 * n * ((n : ℤ) ^ 2 - 1) ∧
          3 * ∑ l ∈ range (n - 2), ent rows i l * ent rows j l = -2 * ((n : ℤ) ^ 2 - 1)) ∧
        (e i ≠ e j →
          3 * OLH.sqdist (rows.getD i []) (rows.getD j [])
            = 2 * ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 1) ∧
          ∑ l ∈ range (n - 2), ent rows i l * ent rows j l = 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at h ⊢
  have hk : k % 2 = 0 := by omega
  have h16 : 16 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul hn hn
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (k + 2) * (k + 2) - 1 = 3 * a := by
    have hm := Nat.mul_mod (k + 2) (k + 2) 3
    have h3' : (k + 2) % 3 = 1 ∨ (k + 2) % 3 = 2 := by omega
    have h1 : ((k + 2) * (k + 2)) % 3 = 1 := by
      rcases h3' with e | e <;> rw [e] at hm <;> omega
    exact ⟨((k + 2) * (k + 2) - 1) / 3, by omega⟩
  have hdiv : ((k + 2) * (k + 2) - 1) / 3 = a := by omega
  rw [hdiv] at hsf
  have haZ : 3 * (a : ℤ) = ((k : ℤ) + 2) ^ 2 - 1 := by
    have e1 : ((3 * a : ℕ) : ℤ) = (((k + 2) * (k + 2) - 1 : ℕ) : ℤ) := by rw [ha]
    rw [Nat.cast_sub (by omega)] at e1
    push_cast at e1
    linarith
  have h3c := three_colN (k + 2)
  push_cast at h3c
  have hcolN : colN (k + 2) = ((k : ℤ) + 2) * a := by
    have e1 : ((k : ℤ) + 2) * (3 * a) = ((k : ℤ) + 2) * (((k : ℤ) + 2) ^ 2 - 1) := by rw [haZ]
    linarith
  have horth' : ∀ l ∈ range k, ∀ l' ∈ range k,
      ∑ i ∈ range (k + 2), ent rows i l * ent rows i l'
        = if l = l' then ((k : ℤ) + 2) * a else 0 := by
    intro l hl l' hl'
    rw [olh_orth h l hl l' hl', hcolN]
  have hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, ent rows i l % 2 = 1 := by
    intro i hi l hl
    have he := (ent_eq h (j := l) (u := i) (mem_range.mp hl) (mem_range.mp hi)).1
    rw [he]
    push_cast
    omega
  have hApos : (0 : ℤ) < a := by
    have : 0 < a := by omega
    exact_mod_cast this
  have hAodd : (a : ℤ) % 2 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, k + 2 = 2 * m := ⟨(k + 2) / 2, by omega⟩
    have e1 : (k + 2) * (k + 2) = 4 * (m * m) := by rw [hm]; ring
    rw [e1] at ha
    generalize m * m = q at ha
    omega
  obtain ⟨e, he, he0, hex, hlen⟩ := signs_of_squarefree k (ent rows) (a : ℤ) horth' (olh_sum h) hk
    hApos hAodd (Int.squarefree_natCast.mpr hsf) hodd
  have hBii : ∀ i, i < k + 2 → B k (ent rows) i i = (k : ℤ) * a :=
    fun i hi => hlen i (mem_range.mpr hi)
  refine ⟨e, fun i hi => he i (mem_range.mpr hi), he0, fun l hl => hex l (mem_range.mpr hl), ?_, ?_⟩
  · intro i hi
    have hb := hBii i hi
    unfold B at hb
    rw [hb]
    push_cast
    linear_combination (k : ℤ) * haZ
  have hs := grp_size (k + 2) e he he0 (k / 2 + 1) (by omega)
  have hg : ∀ l ∈ range k, ∀ i ∈ range (k + 2),
      ∑ j ∈ range (k + 2), (if grpOf e j = grpOf e i then ent rows j l else 0) = 0 :=
    fun l hl => grp_sum (k + 2) e he (fun j => ent rows j l) (olh_sum h l hl) (hex l hl)
  have hN := colN_pos (k + 2) (by omega)
  have htd := two_distances (k + 2) k (ent rows) (colN (k + 2)) (olh_orth h) (grpOf e) (k / 2 + 1)
    hs hg hN (by omega) (by push_cast; omega)
  intro i j hi hj hij
  have hij' := htd i (mem_range.mpr hi) j (mem_range.mpr hj) hij
  have hEq := E_eq k (ent rows) i j
  have hni := hBii i hi
  have hnj := hBii j hj
  rw [olh_sqdist h i j hi hj]
  have hgrp : grpOf e i = grpOf e j ↔ e i = e j := by
    unfold grpOf
    rcases he i (mem_range.mpr hi) with a1 | a1 <;> rcases he j (mem_range.mpr hj) with a2 | a2 <;>
      simp [a1, a2]
  have hn0 : ((k : ℤ) + 2) ≠ 0 := by positivity
  change (e i = e j → 3 * E k (ent rows) i j = _ ∧ 3 * B k (ent rows) i j = _) ∧
    (e i ≠ e j → 3 * E k (ent rows) i j = _ ∧ B k (ent rows) i j = 0)
  constructor
  · intro hl
    have hE := hij'.1 (hgrp.mpr hl)
    have hb : 2 * B k (ent rows) i j = -4 * a := by
      linear_combination hEq + hni + hnj - hE - 2 * hcolN
    constructor
    · rw [hE]
      push_cast
      linarith
    · push_cast
      linarith
  · intro hl
    have hE := hij'.2 (fun hh => hl (hgrp.mp hh))
    push_cast at hE
    have hE2 : E k (ent rows) i j = 2 * k * a := by
      apply mul_left_cancel₀ hn0
      rw [hE, hcolN]
      ring
    constructor
    · rw [hE2]
      push_cast
      linear_combination (2 * (k : ℤ)) * haZ
    · linarith

/-- Under the hypotheses of `two_classes_olh` no two runs are closer than the bound of Theorem 5, so
the design attains the bound. -/
theorem two_classes_far {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : OLH.IsOLH n (n - 2) rows) :
    ∀ i j, i < n → j < n → i ≠ j →
      2 * ((n - 2 : ℕ) : ℤ) * ((n : ℤ) ^ 2 - 1)
        ≤ 3 * OLH.sqdist (rows.getD i []) (rows.getD j []) := by
  obtain ⟨e, -, -, -, -, hd⟩ := two_classes_olh hn h2 h3 hsf h
  intro i j hi hj hij
  have hc : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hn1 : (0 : ℤ) ≤ (n : ℤ) ^ 2 - 1 := by
    have : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  rw [hc]
  by_cases hl : e i = e j
  · rw [((hd i j hi hj hij).1 hl).1]
    nlinarith
  · rw [((hd i j hi hj hij).2 hl).1]

/-- A positive number is squarefree when no `x * x` with `2 ≤ x < b` divides it and `n < b * b`. -/
theorem squarefree_of_forall_lt (n b : ℕ) (hn : 0 < n) (hb : n < b * b)
    (h : ∀ x < b, 2 ≤ x → ¬ x * x ∣ n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hle : p * p ≤ n := Nat.le_of_dvd hn hd
  have hpb : p < b := by
    by_contra hc
    have := Nat.mul_le_mul (Nat.le_of_not_lt hc) (Nat.le_of_not_lt hc)
    omega
  exact h p hpb hp.two_le hd

/-- Theorem 1 (a) allows `n − 2` columns for six numbers of runs `n ≤ 100` that are divisible by 4,
namely 4, 16, 28, 40, 52 and 88.  The number `(n² − 1)/3` is squarefree for five of them and for
`n = 256`; it is `261 = 9 · 29` for `n = 28`. -/
theorem squarefree_examples :
    Squarefree ((4 * 4 - 1) / 3) ∧ Squarefree ((16 * 16 - 1) / 3) ∧
    Squarefree ((40 * 40 - 1) / 3) ∧ Squarefree ((52 * 52 - 1) / 3) ∧
    Squarefree ((88 * 88 - 1) / 3) ∧ Squarefree ((256 * 256 - 1) / 3) ∧
    ¬ Squarefree ((28 * 28 - 1) / 3) := by
  refine ⟨squarefree_of_forall_lt _ 3 (by norm_num) (by norm_num) (by decide),
    squarefree_of_forall_lt _ 10 (by norm_num) (by norm_num) (by decide),
    squarefree_of_forall_lt _ 24 (by norm_num) (by norm_num) (by decide),
    squarefree_of_forall_lt _ 31 (by norm_num) (by norm_num) (by decide),
    squarefree_of_forall_lt _ 51 (by norm_num) (by norm_num) (by decide),
    squarefree_of_forall_lt _ 148 (by norm_num) (by norm_num) (by decide), fun h => ?_⟩
  have h3 := Nat.isUnit_iff.mp (h 3 ⟨29, by norm_num⟩)
  omega

end OLHDist
