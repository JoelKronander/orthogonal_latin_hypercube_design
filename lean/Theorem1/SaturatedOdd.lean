import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Lemmas
import Theorem1.FiveModEight

/-!
# Theorem 1 (b): `n − 1` columns for odd `n`

If an orthogonal Latin hypercube with an odd number `n` of runs and `n − 1` columns exists, then `n` is
a perfect square (`saturated_square_cancel`).  The cancellation of Section 3 leaves the image of the
all-ones vector, of squared length `S n`, and of one or three more coordinate vectors, of squared length
`S`, as an orthogonal basis of `ℚ²` or `ℚ⁴`; the square of its determinant is `S² n` or `S⁴ n`.
-/

open Finset

namespace OLHCancel

open OLHDist

theorem dot_two (x y : ℕ → ℚ) : dot 2 x y = x 0 * y 0 + x 1 * y 1 := by
  unfold dot
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]

theorem square_three_mod_four {n : ℕ} (h4 : n % 4 = 3) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 1) rows) : IsSquare (n : ℚ) := by
  obtain ⟨M, hM⟩ : ∃ M, n + 1 = 4 * M := ⟨(n + 1) / 4, by omega⟩
  have horth := olh_orth h
  have hsum := olh_sum h
  have hlen : rows.length = n := h.1
  have hSpos : (0 : ℤ) < colN n := colN_pos n (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℚ, S = ((colN n : ℤ) : ℚ) := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := by rw [hS]; exact_mod_cast hSpos.ne'
  obtain ⟨α, β, γ, δ, hL⟩ := Nat.sum_four_squares (colN n).toNat
  have hLq : (α : ℚ) ^ 2 + (β : ℚ) ^ 2 + (γ : ℚ) ^ 2 + (δ : ℚ) ^ 2 = S := by
    have e1 : (((colN n).toNat : ℤ)) = colN n := Int.toNat_of_nonneg hSpos.le
    have e2 : ((α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 : ℕ) : ℤ) = colN n := by rw [hL, e1]
    rw [hS, ← e2]; push_cast; ring
  -- the columns, the all-ones vector and the new coordinate vector, with n + 1 coordinates
  obtain ⟨xq, hxq⟩ : ∃ xq : ℕ → ℕ → ℚ, xq = fun l i => ((ent rows i l : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨one, hone⟩ : ∃ one : ℕ → ℚ, one = fun i => if i < n then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨last, hlast⟩ : ∃ last : ℕ → ℚ, last = fun i => if i = n then 1 else 0 := ⟨_, rfl⟩
  have hentn : ∀ l, ent rows n l = 0 := by
    intro l
    have e0 : rows.getD n [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_eq hlen)]
      rfl
    unfold ent
    rw [e0]
    rfl
  have hxn : ∀ l, xq l n = 0 := by
    intro l
    rw [hxq]
    show ((ent rows n l : ℤ) : ℚ) = 0
    rw [hentn]; simp
  have ho : ∀ i ∈ range n, one i = 1 := by
    intro i hi
    rw [hone]
    show (if i < n then (1 : ℚ) else 0) = 1
    rw [if_pos (mem_range.mp hi)]
  have hon : one n = 0 := by
    rw [hone]
    show (if n < n then (1 : ℚ) else 0) = 0
    rw [if_neg (lt_irrefl n)]
  have hl : ∀ i ∈ range n, last i = 0 := by
    intro i hi
    rw [hlast]
    show (if i = n then (1 : ℚ) else 0) = 0
    rw [if_neg (ne_of_lt (mem_range.mp hi))]
  have hln : last n = 1 := by
    rw [hlast]
    show (if n = n then (1 : ℚ) else 0) = 1
    rw [if_pos rfl]
  have hxx : ∀ l, l < n - 1 → ∀ l', l' < n - 1 →
      dot (n + 1) (xq l) (xq l') = if l = l' then S else 0 := by
    intro l hl' l' hl''
    rw [dot_succ, hxn l, zero_mul, add_zero]
    have := horth l (mem_range.mpr hl') l' (mem_range.mpr hl'')
    have e : dot n (xq l) (xq l') = ((∑ i ∈ range n, ent rows i l * ent rows i l' : ℤ) : ℚ) := by
      rw [hxq]; unfold dot; push_cast; rfl
    rw [e, this, hS]
    split_ifs <;> simp
  have hx1 : ∀ l, l < n - 1 → dot (n + 1) (xq l) one = 0 := by
    intro l hl'
    rw [dot_succ, hon, mul_zero, add_zero]
    have := hsum l (mem_range.mpr hl')
    have e : dot n (xq l) one = ((∑ i ∈ range n, ent rows i l : ℤ) : ℚ) := by
      unfold dot
      rw [sum_congr rfl (fun i hi => by rw [ho i hi, mul_one]), hxq]
      push_cast; rfl
    rw [e, this]; simp
  have hxl : ∀ l, dot (n + 1) (xq l) last = 0 := by
    intro l
    rw [dot_succ, hxn l, zero_mul, add_zero]
    exact sum_eq_zero (fun i hi => by rw [hl i hi, mul_zero])
  have h11 : dot (n + 1) one one = (n : ℚ) := by
    rw [dot_succ, hon, mul_zero, add_zero]
    unfold dot
    rw [sum_congr rfl (fun i hi => by rw [ho i hi, mul_one])]
    simp
  have h1l : dot (n + 1) one last = 0 := by
    rw [dot_succ, hon, zero_mul, add_zero]
    exact sum_eq_zero (fun i hi => by rw [hl i hi, mul_zero])
  have hll : dot (n + 1) last last = 1 := by
    have e : dot n last last = 0 := sum_eq_zero (fun i hi => by rw [hl i hi, mul_zero])
    rw [dot_succ, hln, mul_one, e, zero_add]
  -- cancellation
  have e2 : 2 + (n - 1) = 4 * M := by omega
  obtain ⟨a', b', ha', hb', hab'⟩ := cancel2 (n - 1) 2
    (fun l t => S⁻¹ * quat α β γ δ (xq l) t)
    (fun t => (1 : ℚ) * quat α β γ δ one t)
    (fun t => (1 : ℚ) * quat α β γ δ last t)
    (fun l hl' l' hl'' => by
      rw [e2, dot_smul, dot_quat, hLq, ← hM, hxx l hl' l' hl'']
      split_ifs
      · field_simp
      · simp)
    (fun l hl' => by rw [e2, dot_smul, dot_quat, hLq, ← hM, hx1 l hl']; simp)
    (fun l _ => by rw [e2, dot_smul, dot_quat, hLq, ← hM, hxl l]; simp)
  rw [e2, dot_smul, dot_quat, hLq, ← hM, h11, dot_two] at ha'
  rw [e2, dot_smul, dot_quat, hLq, ← hM, hll, dot_two] at hb'
  rw [e2, dot_smul, dot_quat, hLq, ← hM, h1l, dot_two] at hab'
  obtain ⟨d, hd⟩ : ∃ d : ℚ, d = a' 0 * b' 1 - a' 1 * b' 0 := ⟨_, rfl⟩
  have hdd : d * d = S * S * (n : ℚ) := by
    rw [hd]
    linear_combination (b' 0 * b' 0 + b' 1 * b' 1) * ha' + (S * (n : ℚ)) * hb'
      - (a' 0 * b' 0 + a' 1 * b' 1) * hab'
  refine ⟨d / S, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hS0 hS0)]
  linear_combination (-1 : ℚ) * hdd

theorem square_one_mod_four {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 1) rows) : IsSquare (n : ℚ) := by
  obtain ⟨M, hM⟩ : ∃ M, n + 3 = 4 * M := ⟨(n + 3) / 4, by omega⟩
  have horth := olh_orth h
  have hsum := olh_sum h
  have hlen : rows.length = n := h.1
  have hSpos : (0 : ℤ) < colN n := colN_pos n (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℚ, S = ((colN n : ℤ) : ℚ) := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := by rw [hS]; exact_mod_cast hSpos.ne'
  obtain ⟨α, β, γ, δ, hL⟩ := Nat.sum_four_squares (colN n).toNat
  have hLq : (α : ℚ) ^ 2 + (β : ℚ) ^ 2 + (γ : ℚ) ^ 2 + (δ : ℚ) ^ 2 = S := by
    have e1 : (((colN n).toNat : ℤ)) = colN n := Int.toNat_of_nonneg hSpos.le
    have e2 : ((α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 : ℕ) : ℤ) = colN n := by rw [hL, e1]
    rw [hS, ← e2]; push_cast; ring
  obtain ⟨xq, hxq⟩ : ∃ xq : ℕ → ℕ → ℚ, xq = fun l i => ((ent rows i l : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨one, hone⟩ : ∃ one : ℕ → ℚ, one = fun i => if i < n then 1 else 0 := ⟨_, rfl⟩
  have hent : ∀ i l, n ≤ i → ent rows i l = 0 := by
    intro i l hi
    have e0 : rows.getD i [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; exact hi)]
      rfl
    unfold ent
    rw [e0]
    rfl
  have hxz : ∀ l i, n ≤ i → xq l i = 0 := by
    intro l i hi
    rw [hxq]
    show ((ent rows i l : ℤ) : ℚ) = 0
    rw [hent i l hi]; simp
  have ho : ∀ i, i < n → one i = 1 := by
    intro i hi
    rw [hone]
    show (if i < n then (1 : ℚ) else 0) = 1
    rw [if_pos hi]
  have hoz : ∀ i, n ≤ i → one i = 0 := by
    intro i hi
    rw [hone]
    show (if i < n then (1 : ℚ) else 0) = 0
    rw [if_neg (not_lt.mpr hi)]
  have tail0 : ∀ x y : ℕ → ℚ, (∀ i, n ≤ i → x i = 0) → ∑ t ∈ range 3, x (n + t) * y (n + t) = 0 :=
    fun x y hx => sum_eq_zero (fun t _ => by rw [hx (n + t) (Nat.le_add_right n t), zero_mul])
  have hXX : ∀ l, l < n - 1 → ∀ l', l' < n - 1 →
      dot (n + 3) (xq l) (xq l') = if l = l' then S else 0 := by
    intro l hl l' hl'
    rw [dot_split n 3, tail0 _ _ (hxz l), add_zero]
    have := horth l (mem_range.mpr hl) l' (mem_range.mpr hl')
    have e : dot n (xq l) (xq l') = ((∑ i ∈ range n, ent rows i l * ent rows i l' : ℤ) : ℚ) := by
      rw [hxq]; unfold dot; push_cast; rfl
    rw [e, this, hS]
    split_ifs <;> simp
  have hX1 : ∀ l, l < n - 1 → dot (n + 3) (xq l) one = 0 := by
    intro l hl
    rw [dot_split n 3, tail0 _ _ (hxz l), add_zero]
    have := hsum l (mem_range.mpr hl)
    have e : dot n (xq l) one = ((∑ i ∈ range n, ent rows i l : ℤ) : ℚ) := by
      unfold dot
      rw [sum_congr rfl (fun i hi => by rw [ho i (mem_range.mp hi), mul_one]), hxq]
      push_cast; rfl
    rw [e, this]; simp
  have h11 : dot (n + 3) one one = (n : ℚ) := by
    rw [dot_split n 3, tail0 _ _ hoz, add_zero]
    unfold dot
    rw [sum_congr rfl (fun i hi => by rw [ho i (mem_range.mp hi), mul_one])]
    simp
  have hXI : ∀ l j, j < 3 → dot (n + 3) (xq l) (ind (n + j)) = 0 := by
    intro l j hj
    rw [dot_ind _ _ _ (by omega), hxz l _ (Nat.le_add_right n j)]
  have h1I : ∀ j, j < 3 → dot (n + 3) one (ind (n + j)) = 0 := by
    intro j hj
    rw [dot_ind _ _ _ (by omega), hoz _ (Nat.le_add_right n j)]
  have hII : ∀ j, j < 3 → ∀ j', j' < 3 →
      dot (n + 3) (ind (n + j)) (ind (n + j')) = if j = j' then 1 else 0 := by
    intro j hj j' hj'
    rw [dot_ind _ _ _ (by omega)]
    by_cases hjj : j = j'
    · subst hjj; rw [ind_self, if_pos rfl]
    · rw [ind_ne (by omega), if_neg hjj]
  -- the four vectors that are carried through the cancellation
  obtain ⟨A, hA0, hA1, hA2, hA3⟩ : ∃ A : ℕ → ℕ → ℚ,
      A 0 = (fun t => (1 : ℚ) * quat α β γ δ one t) ∧
      A 1 = (fun t => (1 : ℚ) * quat α β γ δ (ind (n + 0)) t) ∧
      A 2 = (fun t => (1 : ℚ) * quat α β γ δ (ind (n + 1)) t) ∧
      A 3 = (fun t => (1 : ℚ) * quat α β γ δ (ind (n + 2)) t) :=
    ⟨fun j => if j = 0 then (fun t => (1 : ℚ) * quat α β γ δ one t)
      else if j = 1 then (fun t => (1 : ℚ) * quat α β γ δ (ind (n + 0)) t)
      else if j = 2 then (fun t => (1 : ℚ) * quat α β γ δ (ind (n + 1)) t)
      else (fun t => (1 : ℚ) * quat α β γ δ (ind (n + 2)) t), rfl, rfl, rfl, rfl⟩
  have e2 : 4 + (n - 1) = 4 * M := by omega
  obtain ⟨a', ha'⟩ := cancelF 4 (n - 1) 4
    (fun l t => S⁻¹ * quat α β γ δ (xq l) t) A
    (fun l hl l' hl' => by
      rw [e2, dot_smul, dot_quat, hLq, ← hM, hXX l hl l' hl']
      split_ifs
      · field_simp
      · simp)
    (fun l hl j hj => by
      interval_cases j
      · rw [hA0, e2, dot_smul, dot_quat, hLq, ← hM, hX1 l hl]; simp
      · rw [hA1, e2, dot_smul, dot_quat, hLq, ← hM, hXI l 0 (by norm_num)]; simp
      · rw [hA2, e2, dot_smul, dot_quat, hLq, ← hM, hXI l 1 (by norm_num)]; simp
      · rw [hA3, e2, dot_smul, dot_quat, hLq, ← hM, hXI l 2 (by norm_num)]; simp)
  have G : ∀ j j' (x y : ℕ → ℚ), j < 4 → j' < 4 → A j = (fun t => (1 : ℚ) * quat α β γ δ x t) →
      A j' = (fun t => (1 : ℚ) * quat α β γ δ y t) → dot 4 (a' j) (a' j') = S * dot (n + 3) x y := by
    intro j j' x y hj hj' hx hy
    rw [ha' j hj j' hj', hx, hy, e2, dot_smul, dot_quat, hLq, ← hM]
    ring
  have g00 : dot 4 (a' 0) (a' 0) = S * n := by rw [G 0 0 _ _ (by norm_num) (by norm_num) hA0 hA0, h11]
  have g01 : dot 4 (a' 0) (a' 1) = 0 := by
    rw [G 0 1 _ _ (by norm_num) (by norm_num) hA0 hA1, h1I 0 (by norm_num), mul_zero]
  have g02 : dot 4 (a' 0) (a' 2) = 0 := by
    rw [G 0 2 _ _ (by norm_num) (by norm_num) hA0 hA2, h1I 1 (by norm_num), mul_zero]
  have g03 : dot 4 (a' 0) (a' 3) = 0 := by
    rw [G 0 3 _ _ (by norm_num) (by norm_num) hA0 hA3, h1I 2 (by norm_num), mul_zero]
  have g11 : dot 4 (a' 1) (a' 1) = S := by
    rw [G 1 1 _ _ (by norm_num) (by norm_num) hA1 hA1, hII 0 (by norm_num) 0 (by norm_num), if_pos rfl,
      mul_one]
  have g22 : dot 4 (a' 2) (a' 2) = S := by
    rw [G 2 2 _ _ (by norm_num) (by norm_num) hA2 hA2, hII 1 (by norm_num) 1 (by norm_num), if_pos rfl,
      mul_one]
  have g33 : dot 4 (a' 3) (a' 3) = S := by
    rw [G 3 3 _ _ (by norm_num) (by norm_num) hA3 hA3, hII 2 (by norm_num) 2 (by norm_num), if_pos rfl,
      mul_one]
  have g12 : dot 4 (a' 1) (a' 2) = 0 := by
    rw [G 1 2 _ _ (by norm_num) (by norm_num) hA1 hA2, hII 0 (by norm_num) 1 (by norm_num),
      if_neg (by norm_num), mul_zero]
  have g13 : dot 4 (a' 1) (a' 3) = 0 := by
    rw [G 1 3 _ _ (by norm_num) (by norm_num) hA1 hA3, hII 0 (by norm_num) 2 (by norm_num),
      if_neg (by norm_num), mul_zero]
  have g23 : dot 4 (a' 2) (a' 3) = 0 := by
    rw [G 2 3 _ _ (by norm_num) (by norm_num) hA2 hA3, hII 1 (by norm_num) 2 (by norm_num),
      if_neg (by norm_num), mul_zero]
  rw [dot_four] at g00 g01 g02 g03 g11 g22 g33 g12 g13 g23
  -- the determinant of the four vectors
  obtain ⟨Mx, hMx⟩ : ∃ Mx : Matrix (Fin 4) (Fin 4) ℚ, Mx = Matrix.of (fun i j => a' i.val j.val) :=
    ⟨_, rfl⟩
  have hG : Mx * Mx.transpose = Matrix.diagonal ![S * (n : ℚ), S, S, S] := by
    rw [hMx]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Function.swap] <;> linarith
  have hdet : Mx.det * Mx.det = S * (n : ℚ) * S * S * S := by
    have h0 := congrArg Matrix.det hG
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_four] at h0
    simpa using h0
  refine ⟨Mx.det / (S * S), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero hS0 hS0) (mul_ne_zero hS0 hS0))]
  linear_combination (-1 : ℚ) * hdet

/-- **Theorem 1 (b), `n − 1` columns.**  An orthogonal Latin hypercube with an odd number `n ≥ 3` of runs
and `n − 1` columns exists only if `n` is a perfect square. -/
theorem saturated_square_cancel {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 1) rows) : ∃ m : ℕ, n = m * m := by
  have h3 : IsSquare (n : ℚ) := by
    have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · exact square_one_mod_four h4 (by omega) rows h
    · exact square_three_mod_four h4 rows h
  obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp h3
  exact ⟨m, hm⟩

end OLHCancel
