import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Theorem4.Converse

/-!
# Proposition 3: designs with `n − 2` columns

Let `n` be even and `(n² − 1)/3 = A = d h²` with `d` squarefree.  The proof uses only that the entries
are odd, that the columns are mutually orthogonal with squared length `n A` and sum zero, that the
number `k = n − 2` of columns is even, and that `A` is odd (`structure_of_array`).

1. There is a non-zero integer vector `w` orthogonal to the columns and to the all-ones vector
   (`exists_kernel`).  Put `W = Σ w_i²`.
2. The square array `N` with the columns of the design, the all-ones column and `w` has `Nᵀ N`
   diagonal (`NN_gram`), so `N (Nᵀ N)⁻¹ Nᵀ = 1`.  Its diagonal says `W t_i = n A w_i²`, where
   `t_i = (n − 1) A − |x_i|²` and `x_i` is the run `i` (`wN_mul_tt`).
3. `(det N)² = (n A)^k n W` (`NN_det_sq`).  As `k` is even, `n W` is a rational square, and so is
   `A t_i`; it is an integer, so it is a perfect square (`isSquare_A_tt`).
4. The entries are odd, `k` is even and `A` is odd, so `t_i` is odd (`tt_odd`) and not zero.  As
   `A = d h²`, the integer `d t_i` is a perfect square, so `t_i = d m_i²` with an integer `m_i > 0`,
   and `z_i = c w_i` is `± m_i` for one rational number `c` (`structure_of_array`).
5. The other entries of `N (Nᵀ N)⁻¹ Nᵀ = 1` (`gram_identity`) then give all inner products of the runs:

   `x_i · x_j = S δ_ij − A − d z_i z_j`,   with `z_i` odd, `Σ z_i = 0`, `Σ z_i² = n h²`.

Hence two runs are at squared distance `2S − d (z_i − z_j)²` (`general_structure_olh`), and the design
either attains the bound of Theorem 4 or has two runs at squared distance at most `2S − d (2h + 2)²`
(`gap_olh`).  For `h = 1` only the first case is left; this is Theorem 5 (`Theorem5/TwoClasses.lean`).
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
/-- **The resolution of the identity.**  For the rows `i` and `j`,
`x_i · x_j / S + 1/n + w_i w_j / |w|² = δ_ij`; here without denominators. -/
theorem gram_identity (hS : S ≠ 0) (hW : wN k w ≠ 0) (i j : ℕ) (hi : i < k + 2) (hj : j < k + 2) :
    wN k w * ((k : ℤ) + 2) * (∑ l ∈ range k, x i l * x j l) + S * wN k w
      + S * ((k : ℤ) + 2) * (w i * w j) = if i = j then S * ((k : ℤ) + 2) * wN k w else 0 := by
  classical
  have hk2 : ((k : ℤ) + 2) ≠ 0 := by positivity
  have hdd : ∀ c : Fin (k + 2), ((dd k S w c : ℤ) : ℚ) ≠ 0 := by
    intro c
    have : dd k S w c ≠ 0 := by
      unfold dd; split_ifs
      · exact hS
      · exact hk2
      · exact hW
    exact_mod_cast this
  have h2 : (Matrix.diagonal (fun c : Fin (k + 2) => ((dd k S w c : ℤ) : ℚ)⁻¹)
      * (NQ k x w).transpose) * NQ k x w = 1 := by
    rw [Matrix.mul_assoc, NQ_gram k x S w horth hsum hw0 hwx, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext c
    exact inv_mul_cancel₀ (hdd c)
  have h3 := mul_eq_one_comm.mp h2
  have h4 := congrFun (congrFun h3 ⟨i, hi⟩) ⟨j, hj⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h4
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, NQ, Matrix.of_apply, Fin.mk.injEq] at h4
  rw [Fin.sum_univ_eq_sum_range (fun c => ((cf k x w i c : ℤ) : ℚ)
      * ((((dd k S w c : ℤ) : ℚ))⁻¹ * ((cf k x w j c : ℤ) : ℚ))) (k + 2),
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_congr rfl (fun c hc => by
      rw [cf_lt k x w i (mem_range.mp hc), cf_lt k x w j (mem_range.mp hc)]
      simp [dd, mem_range.mp hc]; ring :
      ∀ c ∈ range k, ((cf k x w i c : ℤ) : ℚ) * ((((dd k S w c : ℤ) : ℚ))⁻¹
        * ((cf k x w j c : ℤ) : ℚ)) = (S : ℚ)⁻¹ * ((x i c : ℚ) * (x j c : ℚ))),
    ← Finset.mul_sum, cf_k k x w i, cf_k k x w j, cf_last k x w i, cf_last k x w j] at h4
  have hd1 : dd k S w k = (k : ℤ) + 2 := by simp [dd]
  have hd2 : dd k S w (k + 1) = wN k w := by simp [dd]
  rw [hd1, hd2] at h4
  have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast hS
  have hWq : ((wN k w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hW
  have hkq : (((k : ℤ) + 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hk2
  have key : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * (∑ l ∈ range k, (x i l : ℚ) * (x j l : ℚ))
      + (S : ℚ) * ((wN k w : ℤ) : ℚ) + (S : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((w i : ℚ) * (w j : ℚ))
      = (S : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((wN k w : ℤ) : ℚ) * (if i = j then 1 else 0) := by
    generalize (if i = j then (1 : ℚ) else 0) = δ at h4 ⊢
    generalize (∑ l ∈ range k, (x i l : ℚ) * (x j l : ℚ)) = P at h4 ⊢
    field_simp at h4
    push_cast at h4 ⊢
    linarith
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, mul_one] at key ⊢
    exact_mod_cast key
  · simp only [hij, ↓reduceIte, mul_zero] at key ⊢
    exact_mod_cast key

include horth hsum hw0 hwx in
/-- The diagonal of the resolution of the identity: `|x_i|²/S + 1/n + w_i²/|w|² = 1`. -/
theorem row_identity (hS : S ≠ 0) (hW : wN k w ≠ 0) (i : ℕ) (hi : i < k + 2) :
    wN k w * ((k : ℤ) + 2) * (∑ l ∈ range k, x i l * x i l) + S * wN k w
      + S * ((k : ℤ) + 2) * (w i * w i) = S * ((k : ℤ) + 2) * wN k w := by
  have h := gram_identity k x S w horth hsum hw0 hwx hS hW i i hi hi
  rwa [ite_eq_left rfl] at h

end square

/-! ## The arithmetic -/

theorem isSquare_of_sq_mul {d y c : ℤ} (hd : d ≠ 0) (h : d ^ 2 * y = c ^ 2) : IsSquare y := by
  have hdvd : d ^ 2 ∣ c ^ 2 := ⟨y, h.symm⟩
  obtain ⟨e, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
  refine ⟨e, ?_⟩
  have h2 : d ^ 2 * y = d ^ 2 * (e * e) := by rw [h]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hd) h2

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

/-- A number divisible by `p * p` with `p ≥ 2` is not squarefree. -/
theorem not_squarefree_of_sq_dvd (n p : ℕ) (hp : 2 ≤ p) (h : p * p ∣ n) : ¬ Squarefree n := by
  intro hs
  have h1 := Nat.isUnit_iff.mp (hs p h)
  omega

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

end core

section general

variable (k : ℕ) (x : ℕ → ℕ → ℤ) (A : ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then ((k : ℤ) + 2) * A else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0)

include horth hsum in
/-- **The inner products of the rows, for an integer array.**  Let `x` have `n = k + 2` rows and `k`
columns, with `k` even, all entries odd, the columns mutually orthogonal with squared length `n A` and
sum zero, and let `A = d h²` be odd with `d` squarefree.  Then there are odd integers `z i` with sum
zero and `Σ z_i² = n h²`, orthogonal to the columns, such that the rows `i` and `j` have inner product
`n A δ_ij − A − d z_i z_j`. -/
theorem structure_of_array (hk : k % 2 = 0) (hApos : 0 < A) (hAodd : A % 2 = 1)
    (d h : ℤ) (hd : Squarefree d) (hdpos : 0 < d) (hhpos : 0 < h) (hAdh : A = d * h ^ 2)
    (hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, x i l % 2 = 1) :
    ∃ z : ℕ → ℤ, (∀ i ∈ range (k + 2), z i % 2 = 1) ∧ ∑ i ∈ range (k + 2), z i = 0 ∧
      ∑ i ∈ range (k + 2), z i * z i = ((k : ℤ) + 2) * h ^ 2 ∧
      (∀ l ∈ range k, ∑ i ∈ range (k + 2), z i * x i l = 0) ∧
      ∀ i ∈ range (k + 2), ∀ j ∈ range (k + 2),
        B k x i j = (if i = j then ((k : ℤ) + 2) * A else 0) - A - d * (z i * z j) := by
  obtain ⟨w, ⟨j0, hj0, hwj0⟩, hw0, hwx⟩ := exists_kernel k x
  have hWpos : 0 < wN k w := by
    unfold wN
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (w i)) ⟨j0, hj0, mul_self_pos.mpr hwj0⟩
  have hW : wN k w ≠ 0 := ne_of_gt hWpos
  have hA : A ≠ 0 := ne_of_gt hApos
  have hk2 : (0 : ℤ) < (k : ℤ) + 2 := by positivity
  -- every t_i is d times the square of a positive integer
  have hm : ∀ i ∈ range (k + 2), ∃ m : ℤ, 0 < m ∧ tt k x A i = d * m ^ 2 := by
    intro i hi
    have hsq := isSquare_A_tt k x A w horth hsum hw0 hwx hk hA hW i (mem_range.mp hi)
    have hsq2 : IsSquare (d * tt k x A i) := by
      obtain ⟨c, hc⟩ := hsq
      generalize tt k x A i = T at hc ⊢
      refine isSquare_of_sq_mul (ne_of_gt hhpos) (c := c) ?_
      rw [pow_two c, ← hc, hAdh]
      ring
    obtain ⟨u, hu⟩ := hd.dvd_of_isSquare_mul hsq2
    have hsq3 : IsSquare u := by
      obtain ⟨c, hc⟩ := hsq2
      refine isSquare_of_sq_mul (ne_of_gt hdpos) (c := c) ?_
      rw [pow_two c, ← hc, hu]
      ring
    obtain ⟨m0, hm0⟩ := hsq3
    have hodd_t := tt_odd k x A hk hAodd i (hodd i hi)
    have hm0ne : m0 ≠ 0 := by
      rintro rfl
      rw [hu, hm0] at hodd_t
      simp at hodd_t
    refine ⟨|m0|, abs_pos.mpr hm0ne, ?_⟩
    rw [hu, hm0, sq_abs]
    ring
  choose! m hm using hm
  have h0 : (0 : ℕ) ∈ range (k + 2) := mem_range.mpr (by omega)
  have hWt : ∀ i ∈ range (k + 2), wN k w * (d * m i ^ 2) = ((k : ℤ) + 2) * A * (w i * w i) := by
    intro i hi
    rw [← (hm i hi).2]
    exact wN_mul_tt k x A w horth hsum hw0 hwx hA hW i (mem_range.mp hi)
  have hw0ne : w 0 ≠ 0 := by
    intro hz
    have h1 := hWt 0 h0
    rw [hz] at h1
    have hpos : 0 < wN k w * (d * m 0 ^ 2) := mul_pos hWpos (mul_pos hdpos (pow_pos (hm 0 h0).1 2))
    linarith
  -- the rational factor c with c² W d = n A
  have hw0q : (w 0 : ℚ) ≠ 0 := by exact_mod_cast hw0ne
  have hWq : ((wN k w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hW
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
  have hk2q : (((k : ℤ) + 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hk2)
  have hWtq : ∀ i ∈ range (k + 2), ((wN k w : ℤ) : ℚ) * ((d : ℚ) * (m i : ℚ) ^ 2)
      = (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * ((w i : ℚ) * (w i : ℚ)) := by
    intro i hi
    exact_mod_cast hWt i hi
  obtain ⟨c, hc2⟩ : ∃ c : ℚ, c ^ 2 * ((wN k w : ℤ) : ℚ) * (d : ℚ)
      = (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) := by
    refine ⟨(m 0 : ℚ) / (w 0 : ℚ), ?_⟩
    have h1 := hWtq 0 h0
    field_simp
    linarith
  have hcw : ∀ i ∈ range (k + 2), (c * (w i : ℚ)) * (c * (w i : ℚ)) = (m i : ℚ) * (m i : ℚ) := by
    intro i hi
    have hq := hWtq i hi
    have h1 : ((wN k w : ℤ) : ℚ) * (d : ℚ) * ((c * (w i : ℚ)) * (c * (w i : ℚ)))
        = ((wN k w : ℤ) : ℚ) * (d : ℚ) * ((m i : ℚ) * (m i : ℚ)) := by
      linear_combination ((w i : ℚ) * (w i : ℚ)) * hc2 - hq
    exact mul_left_cancel₀ (mul_ne_zero hWq hdq) h1
  -- the integers z_i = c w_i = ± m_i
  let z : ℕ → ℤ := fun i => if c * (w i : ℚ) = (m i : ℚ) then m i else -m i
  have hz : ∀ i ∈ range (k + 2), ((z i : ℤ) : ℚ) = c * (w i : ℚ) := by
    intro i hi
    simp only [z]
    split_ifs with h'
    · exact h'.symm
    · rcases mul_self_eq_mul_self_iff.mp (hcw i hi) with h1 | h1
      · exact absurd h1 h'
      · push_cast
        exact h1.symm
  have hzz : ∀ i, z i * z i = m i ^ 2 := by
    intro i
    simp only [z]
    split_ifs <;> ring
  have hmodd : ∀ i ∈ range (k + 2), m i % 2 = 1 := by
    intro i hi
    have hodd_t := tt_odd k x A hk hAodd i (hodd i hi)
    rw [(hm i hi).2] at hodd_t
    rcases Int.emod_two_eq_zero_or_one (m i) with h1 | h1
    · obtain ⟨q, hq⟩ : ∃ q : ℤ, m i = 2 * q := ⟨m i / 2, by omega⟩
      have e : d * m i ^ 2 = 2 * (2 * d * q * q) := by rw [hq]; ring
      rw [e] at hodd_t
      omega
    · exact h1
  refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hmodd i hi
    simp only [z]
    split_ifs <;> omega
  · have h1 : ((∑ i ∈ range (k + 2), z i : ℤ) : ℚ) = 0 := by
      push_cast
      rw [Finset.sum_congr rfl hz, ← Finset.mul_sum]
      have h2 : (∑ i ∈ range (k + 2), (w i : ℚ)) = 0 := by exact_mod_cast hw0
      rw [h2, mul_zero]
    exact_mod_cast h1
  · have hs := sum_tt k x A horth
    rw [Finset.sum_congr rfl fun i hi => (hm i hi).2, ← Finset.mul_sum] at hs
    rw [Finset.sum_congr rfl fun i _ => hzz i]
    apply mul_left_cancel₀ (ne_of_gt hdpos)
    rw [hs, hAdh]
    ring
  · intro l hl
    have h1 : ((∑ i ∈ range (k + 2), z i * x i l : ℤ) : ℚ) = 0 := by
      push_cast
      have e : ∀ i ∈ range (k + 2), ((z i : ℤ) : ℚ) * (x i l : ℚ) = c * ((w i : ℚ) * (x i l : ℚ)) :=
        fun i hi => by rw [hz i hi]; ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      have h2 : (∑ i ∈ range (k + 2), (w i : ℚ) * (x i l : ℚ)) = 0 := by exact_mod_cast hwx l hl
      rw [h2, mul_zero]
    exact_mod_cast h1
  · intro i hi j hj
    have hg := gram_identity k x (((k : ℤ) + 2) * A) w horth hsum hw0 hwx
      (mul_ne_zero (ne_of_gt hk2) hA) hW i j (mem_range.mp hi) (mem_range.mp hj)
    have hB : B k x i j = ∑ l ∈ range k, x i l * x j l := rfl
    rw [← hB] at hg
    have hzi := hz i hi
    have hzj := hz j hj
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte] at hg ⊢
      have hgq : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((B k x j j : ℤ) : ℚ)
          + (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * ((wN k w : ℤ) : ℚ)
          + (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((w j : ℚ) * (w j : ℚ))
          = (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((wN k w : ℤ) : ℚ) := by
        exact_mod_cast hg
      have key : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((B k x j j : ℤ) : ℚ)
          = ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ)
            * ((((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) - (A : ℚ) - (d : ℚ) * (((z j : ℤ) : ℚ) * ((z j : ℤ) : ℚ))) := by
        rw [hzj]
        linear_combination hgq + ((((k : ℤ) + 2 : ℤ) : ℚ) * (w j : ℚ) * (w j : ℚ)) * hc2
      have key2 := mul_left_cancel₀ (mul_ne_zero hWq hk2q) key
      exact_mod_cast key2
    · simp only [hij, ↓reduceIte] at hg ⊢
      have hgq : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((B k x i j : ℤ) : ℚ)
          + (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * ((wN k w : ℤ) : ℚ)
          + (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((w i : ℚ) * (w j : ℚ))
          = 0 := by
        exact_mod_cast hg
      have key : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((B k x i j : ℤ) : ℚ)
          = ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ)
            * (0 - (A : ℚ) - (d : ℚ) * (((z i : ℤ) : ℚ) * ((z j : ℤ) : ℚ))) := by
        rw [hzi, hzj]
        linear_combination hgq + ((((k : ℤ) + 2 : ℤ) : ℚ) * (w i : ℚ) * (w j : ℚ)) * hc2
      have key2 := mul_left_cancel₀ (mul_ne_zero hWq hk2q) key
      exact_mod_cast key2

end general

/-! ## Orthogonal Latin hypercubes with `n − 2` columns -/

/-- **Proposition 3, the distances.**  Let `n ≥ 4` be even and `n² − 1 = 3 d h²` with `d` squarefree.
For every orthogonal Latin hypercube with `n` runs and `n − 2` columns there are odd integers `z_i`
with `Σ z_i = 0` and `Σ z_i² = n h²`, orthogonal to the columns, such that two different runs `i` and
`j` are at squared distance `2S − d (z_i − z_j)²`. -/
theorem general_structure_olh {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (d h : ℕ) (hd : Squarefree d) (hA : n * n - 1 = 3 * (d * h ^ 2))
    (hOLH : OLH.IsOLH n (n - 2) rows) :
    ∃ z : ℕ → ℤ, (∀ i, i < n → z i % 2 = 1) ∧ ∑ i ∈ range n, z i = 0 ∧
      ∑ i ∈ range n, z i * z i = (n : ℤ) * (h : ℤ) ^ 2 ∧
      (∀ l, l < n - 2 → ∑ i ∈ range n, z i * ent rows i l = 0) ∧
      ∀ i j, i < n → j < n → i ≠ j →
        3 * OLH.sqdist (rows.getD i []) (rows.getD j [])
          = 2 * n * ((n : ℤ) ^ 2 - 1) - 3 * d * (z i - z j) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hOLH ⊢
  have hk : k % 2 = 0 := by omega
  have h16 : 16 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul hn hn
  have hdh : 0 < d * h ^ 2 := by omega
  have hdpos : 0 < d := Nat.pos_of_mul_pos_right hdh
  have hhpos : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hdh; simp at hdh
    · exact h0
  have haZ : 3 * ((d : ℤ) * (h : ℤ) ^ 2) = ((k : ℤ) + 2) ^ 2 - 1 := by
    have e1 : ((3 * (d * h ^ 2) : ℕ) : ℤ) = (((k + 2) * (k + 2) - 1 : ℕ) : ℤ) := by rw [hA]
    rw [Nat.cast_sub (by omega)] at e1
    push_cast at e1
    linarith
  have h3c := three_colN (k + 2)
  push_cast at h3c
  have hcolN : colN (k + 2) = ((k : ℤ) + 2) * ((d : ℤ) * (h : ℤ) ^ 2) := by
    have e1 : ((k : ℤ) + 2) * (3 * ((d : ℤ) * (h : ℤ) ^ 2))
        = ((k : ℤ) + 2) * (((k : ℤ) + 2) ^ 2 - 1) := by rw [haZ]
    linarith
  have horth' : ∀ l ∈ range k, ∀ l' ∈ range k,
      ∑ i ∈ range (k + 2), ent rows i l * ent rows i l'
        = if l = l' then ((k : ℤ) + 2) * ((d : ℤ) * (h : ℤ) ^ 2) else 0 := by
    intro l hl l' hl'
    rw [olh_orth hOLH l hl l' hl', hcolN]
  have hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, ent rows i l % 2 = 1 := by
    intro i hi l hl
    have he := (ent_eq hOLH (j := l) (u := i) (mem_range.mp hl) (mem_range.mp hi)).1
    rw [he]
    push_cast
    omega
  have hApos : (0 : ℤ) < (d : ℤ) * (h : ℤ) ^ 2 := by exact_mod_cast hdh
  have hAodd : ((d : ℤ) * (h : ℤ) ^ 2) % 2 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, k + 2 = 2 * m := ⟨(k + 2) / 2, by omega⟩
    have e1 : (k + 2) * (k + 2) = 4 * (m * m) := by rw [hm]; ring
    rw [e1] at hA h16
    have e2 : (d * h ^ 2) % 2 = 1 := by
      generalize m * m = q at hA h16
      generalize d * h ^ 2 = a at hA
      omega
    have e3 : (((d * h ^ 2 : ℕ)) : ℤ) % 2 = 1 := by exact_mod_cast e2
    push_cast at e3
    exact e3
  obtain ⟨z, hzodd, hz0, hzz, hzx, hB⟩ := structure_of_array k (ent rows) ((d : ℤ) * (h : ℤ) ^ 2)
    horth' (olh_sum hOLH) hk hApos hAodd (d : ℤ) (h : ℤ) (Int.squarefree_natCast.mpr hd)
    (by exact_mod_cast hdpos) (by exact_mod_cast hhpos) rfl hodd
  refine ⟨z, fun i hi => hzodd i (mem_range.mpr hi), hz0, ?_, fun l hl => hzx l (mem_range.mpr hl), ?_⟩
  · rw [hzz]
    push_cast
    ring
  · intro i j hi hj hij
    rw [olh_sqdist hOLH i j hi hj, E_eq]
    have hii := hB i (mem_range.mpr hi) i (mem_range.mpr hi)
    have hjj := hB j (mem_range.mpr hj) j (mem_range.mpr hj)
    have hij' := hB i (mem_range.mpr hi) j (mem_range.mpr hj)
    simp only [↓reduceIte] at hii hjj
    simp only [hij, ↓reduceIte] at hij'
    rw [hii, hjj, hij']
    push_cast
    linear_combination (2 * ((k : ℤ) + 2) - 0) * haZ

/-- **Proposition 3, the two cases.**  Under the hypotheses of `general_structure_olh`, either no two
runs are closer than the bound of Theorem 4, or two runs are at squared distance at most
`2S − d (2h + 2)²`. -/
theorem gap_olh {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (d h : ℕ) (hd : Squarefree d) (hA : n * n - 1 = 3 * (d * h ^ 2))
    (hOLH : OLH.IsOLH n (n - 2) rows) :
    (∀ i j, i < n → j < n → i ≠ j →
      2 * ((n - 2 : ℕ) : ℤ) * ((n : ℤ) ^ 2 - 1)
        ≤ 3 * OLH.sqdist (rows.getD i []) (rows.getD j [])) ∨
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * OLH.sqdist (rows.getD i []) (rows.getD j [])
        ≤ 2 * n * ((n : ℤ) ^ 2 - 1) - 3 * d * (2 * (h : ℤ) + 2) ^ 2 := by
  obtain ⟨z, hzodd, _, _, _, hdist⟩ := general_structure_olh hn h2 d h hd hA hOLH
  have hne : (range n).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (range n) z hne
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (range n) z hne
  have haZ : 3 * ((d : ℤ) * (h : ℤ) ^ 2) = (n : ℤ) ^ 2 - 1 := by
    have h16 : 16 ≤ n * n := Nat.mul_le_mul hn hn
    have e1 : ((3 * (d * h ^ 2) : ℕ) : ℤ) = ((n * n - 1 : ℕ) : ℤ) := by rw [hA]
    rw [Nat.cast_sub (by omega)] at e1
    push_cast at e1
    linarith
  have hd0 : (0 : ℤ) ≤ d := by positivity
  by_cases hr : z a - z b ≤ 2 * (h : ℤ)
  · left
    intro i j hi hj hij
    rw [hdist i j hi hj hij]
    have h1 : z i - z j ≤ 2 * (h : ℤ) := by
      have := hamax i (mem_range.mpr hi)
      have := hbmin j (mem_range.mpr hj)
      linarith
    have h2' : -(2 * (h : ℤ)) ≤ z i - z j := by
      have := hamax j (mem_range.mpr hj)
      have := hbmin i (mem_range.mpr hi)
      linarith
    have hsq : (z i - z j) ^ 2 ≤ (2 * (h : ℤ)) ^ 2 := by nlinarith
    have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega)]; rfl
    rw [hcast]
    nlinarith
  · right
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have hab : a ≠ b := by
      rintro rfl
      have : (0 : ℤ) ≤ 2 * (h : ℤ) := by positivity
      linarith
    refine ⟨a, b, ha', hb', hab, ?_⟩
    rw [hdist a b ha' hb' hab]
    have hoa := hzodd a ha'
    have hob := hzodd b hb'
    have hge : 2 * (h : ℤ) + 2 ≤ z a - z b := by omega
    have hsq : (2 * (h : ℤ) + 2) ^ 2 ≤ (z a - z b) ^ 2 := by
      have : (0 : ℤ) ≤ 2 * (h : ℤ) + 2 := by positivity
      nlinarith
    nlinarith

/-- **28 runs.**  Here `(n² − 1)/3 = 261 = 29 · 3²`.  Every orthogonal Latin hypercube with 28 runs and
26 columns either attains the bound of Theorem 4, which is `13572`, or has two runs at squared
distance at most `12760`. -/
theorem gap_28 {rows : List (List ℤ)} (hOLH : OLH.IsOLH 28 26 rows) :
    (∀ i j, i < 28 → j < 28 → i ≠ j →
      13572 ≤ OLH.sqdist (rows.getD i []) (rows.getD j [])) ∨
    ∃ i j, i < 28 ∧ j < 28 ∧ i ≠ j ∧ OLH.sqdist (rows.getD i []) (rows.getD j []) ≤ 12760 := by
  have h29 : Squarefree 29 := squarefree_of_forall_lt 29 6 (by norm_num) (by norm_num) (by decide)
  rcases gap_olh (n := 28) (by norm_num) (by norm_num) 29 3 h29 (by norm_num) hOLH with h | h
  · left
    intro i j hi hj hij
    have := h i j hi hj hij
    generalize OLH.sqdist (rows.getD i []) (rows.getD j []) = s at this ⊢
    norm_num at this
    omega
  · right
    obtain ⟨i, j, hi, hj, hij, hle⟩ := h
    refine ⟨i, j, hi, hj, hij, ?_⟩
    generalize OLH.sqdist (rows.getD i []) (rows.getD j []) = s at hle ⊢
    norm_num at hle
    omega

end OLHDist
