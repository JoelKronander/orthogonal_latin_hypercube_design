import Theorem6.General

/-!
# Designs with `n − 2` columns for odd `n` (not in the paper)

The argument of Theorem 6 for an odd number of columns.  Let `n = k + 2` with `k` odd, let the columns
be mutually orthogonal with squared length `n A` and sum zero, and write `n = n₀ f²` with `n₀`
squarefree.  Then there is an integer vector `s` that sums to zero, is orthogonal to every column and
has squared length `f² A`, and row `i` has squared length `(n − 1) A − n₀ s_i²` (`vector_of_odd`).

So `X Xᵀ = S I − A J − n₀ s sᵀ` is known once `s` is.  For 11 runs and 9 columns, in the integer
scaling of the paper (entries `−10, −8, …, 10`), `s` has squares summing to 40, and the run `i` has
squared length `400 − 11 s_i²` (`vector_11`).  The proof differs from the even case in one step: the
determinant of the completed array now shows that `A W` is a perfect square.
-/

open Finset

namespace OLHDist

section oddk

variable (k : ℕ) (x : ℕ → ℕ → ℤ) (A : ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then ((k : ℤ) + 2) * A else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0)

include horth hsum in
/-- **The missing direction for an odd number of columns.** -/
theorem vector_of_odd (hk : k % 2 = 1) (hApos : 0 < A) (n0 f : ℤ)
    (hn : (k : ℤ) + 2 = n0 * f ^ 2) (hn0 : Squarefree n0) :
    ∃ s : ℕ → ℤ, ∑ i ∈ range (k + 2), s i = 0 ∧
      (∀ l ∈ range k, ∑ i ∈ range (k + 2), s i * x i l = 0) ∧
      ∑ i ∈ range (k + 2), s i * s i = f ^ 2 * A ∧
      ∀ i ∈ range (k + 2), ∑ l ∈ range k, x i l * x i l = ((k : ℤ) + 1) * A - n0 * (s i * s i) := by
  obtain ⟨w, ⟨j, hj, hwj⟩, hw0, hwx⟩ := exists_kernel k x
  have hWpos : 0 < wN k w := by
    unfold wN
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (w i)) ⟨j, hj, mul_self_pos.mpr hwj⟩
  have hW : wN k w ≠ 0 := ne_of_gt hWpos
  have hA : A ≠ 0 := ne_of_gt hApos
  have hk2 : ((k : ℤ) + 2) ≠ 0 := by positivity
  have hnA : ((k : ℤ) + 2) * A ≠ 0 := mul_ne_zero hk2 hA
  have hn00 : n0 ≠ 0 := hn0.ne_zero
  -- the determinant: `A W` is a perfect square
  obtain ⟨h, hh⟩ : ∃ h, k = 2 * h + 1 := ⟨k / 2, by omega⟩
  have hD := NN_det_sq k x (((k : ℤ) + 2) * A) w horth hsum hw0 hwx
  have hp : (((k : ℤ) + 2) * A) ^ k = ((((k : ℤ) + 2) * A) ^ h) ^ 2 * (((k : ℤ) + 2) * A) := by
    rw [hh, pow_succ, pow_mul']
  have hsqAW : IsSquare (A * wN k w) := by
    apply isSquare_of_sq_mul (d := (((k : ℤ) + 2) * A) ^ h * ((k : ℤ) + 2))
      (mul_ne_zero (pow_ne_zero _ hnA) hk2) (c := (NN k x w).det)
    rw [hD, hp]
    ring
  obtain ⟨q, hq⟩ := hsqAW
  -- t_i = n0 c_i²
  have hex : ∀ i, ∃ c : ℤ, i ∈ range (k + 2) → tt k x A i = n0 * c ^ 2 := by
    intro i
    by_cases hi : i ∈ range (k + 2)
    · have hWt := wN_mul_tt k x A w horth hsum hw0 hwx hA hW i (mem_range.mp hi)
      have hsq : IsSquare (n0 * wN k w ^ 2 * tt k x A i) :=
        ⟨n0 * f * q * w i, by
          linear_combination (n0 * wN k w) * hWt + (n0 * wN k w * A * (w i * w i)) * hn
            + (n0 ^ 2 * f ^ 2 * (w i * w i)) * hq⟩
      obtain ⟨c, hc⟩ := eq_mul_sq_of_isSquare hn0 hW hsq
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun hcontra => absurd hcontra hi⟩
  choose c hc using hex
  have hWc : ∀ i ∈ range (k + 2),
      wN k w * (n0 * c i ^ 2) = ((k : ℤ) + 2) * A * (w i * w i) := by
    intro i hi
    have h1 := wN_mul_tt k x A w horth hsum hw0 hwx hA hW i (mem_range.mp hi)
    rw [hc i hi] at h1
    exact h1
  have hcj : c j ≠ 0 := by
    intro h0
    have h1 := hWc j hj
    rw [h0] at h1
    have : ((k : ℤ) + 2) * A * (w j * w j) ≠ 0 := mul_ne_zero hnA (mul_ne_zero hwj hwj)
    apply this
    rw [← h1]
    ring
  have hcross : ∀ i ∈ range (k + 2), w i * c j = w j * c i ∨ w i * c j = -(w j * c i) := by
    intro i hi
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    apply mul_left_cancel₀ hnA
    linear_combination (-(c j ^ 2)) * hWc i hi + (c i ^ 2) * hWc j hj
  let s : ℕ → ℤ := fun i => if w i * c j = w j * c i then c i else -c i
  have hs : ∀ i ∈ range (k + 2), w i * c j = w j * s i := by
    intro i hi
    by_cases hcase : w i * c j = w j * c i
    · simp only [s, hcase, ite_true]
    · rcases hcross i hi with h' | h'
      · exact absurd h' hcase
      · simp only [s, hcase, ite_false]
        rw [h']; ring
  have hsq : ∀ i, s i * s i = c i ^ 2 := by
    intro i
    by_cases hcase : w i * c j = w j * c i
    · simp only [s, hcase, ite_true]; ring
    · simp only [s, hcase, ite_false]; ring
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hwj
    rw [Finset.mul_sum, mul_zero]
    have : ∑ i ∈ range (k + 2), w j * s i = ∑ i ∈ range (k + 2), w i * c j :=
      Finset.sum_congr rfl fun i hi => (hs i hi).symm
    rw [this, ← Finset.sum_mul, hw0, zero_mul]
  · intro l hl
    apply mul_left_cancel₀ hwj
    rw [Finset.mul_sum, mul_zero]
    have : ∑ i ∈ range (k + 2), w j * (s i * x i l) = ∑ i ∈ range (k + 2), c j * (w i * x i l) :=
      Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, ← hs i hi]; ring
    rw [this, ← Finset.mul_sum, hwx l hl, mul_zero]
  · apply mul_left_cancel₀ hn00
    have h1 := sum_tt k x A horth
    have h2 : ∑ i ∈ range (k + 2), tt k x A i = ∑ i ∈ range (k + 2), n0 * (s i * s i) :=
      Finset.sum_congr rfl fun i hi => by rw [hc i hi, hsq i]
    rw [h2, ← Finset.mul_sum] at h1
    linear_combination h1 + A * hn
  · intro i hi
    have h1 := hc i hi
    unfold tt at h1
    rw [hsq i]
    linarith

end oddk

/-- **11 runs.**  For every orthogonal Latin hypercube with 11 runs and 9 columns (entries
`−10, −8, …, 10`) there is an integer vector `s` that sums to zero, is orthogonal to every column and
whose squares sum to 40, and the run `i` has squared length `400 − 11 s_i²`. -/
theorem vector_11 {rows : List (List ℤ)} (h : OLH.IsOLH 11 9 rows) :
    ∃ s : ℕ → ℤ, ∑ i ∈ range 11, s i = 0 ∧
      (∀ l, l < 9 → ∑ i ∈ range 11, s i * ent rows i l = 0) ∧
      ∑ i ∈ range 11, s i * s i = 40 ∧
      ∀ i, i < 11 → ∑ l ∈ range 9, ent rows i l * ent rows i l = 400 - 11 * (s i * s i) := by
  have h3c := three_colN 11
  have hcolN : colN 11 = ((9 : ℕ) + 2 : ℤ) * 40 := by
    norm_num at h3c ⊢
    omega
  have horth' : ∀ l ∈ range 9, ∀ l' ∈ range 9,
      ∑ i ∈ range (9 + 2), ent rows i l * ent rows i l'
        = if l = l' then (((9 : ℕ) : ℤ) + 2) * 40 else 0 := by
    intro l hl l' hl'
    rw [olh_orth h l hl l' hl', hcolN]
  have hsf : Squarefree (11 : ℤ) :=
    Int.squarefree_natCast.mpr (squarefree_of_forall_lt 11 4 (by norm_num) (by norm_num) (by decide))
  obtain ⟨s, h1, h2, h3, h4⟩ := vector_of_odd 9 (ent rows) 40 horth' (olh_sum h) (by norm_num)
    (by norm_num) 11 1 (by norm_num) hsf
  refine ⟨s, h1, fun l hl => h2 l (mem_range.mpr hl), ?_, fun i hi => ?_⟩
  · rw [h3]; norm_num
  · have := h4 i (mem_range.mpr hi)
    rw [this]
    norm_num

end OLHDist
