import Theorem1.Cancellation

/-!
# Theorem 1 (b) for `n ≡ 7 (mod 8)`: three squares

Let `n ≡ 7 (mod 8)` and suppose an orthogonal Latin hypercube with `n` runs and `n − 3` columns exists.
Then 4 divides `n + 1`.  Add one coordinate.  As in `Theorem1/Cancellation.lean`, the quaternion matrix
on blocks of four coordinates turns the `n − 3` columns into orthonormal vectors of `ℚ^(n+1)`, and the
images `a` of the all-ones vector and `b` of the new coordinate vector are orthogonal to them and to
each other, with `a · a = S n` and `b · b = S`.  Cancellation (`cancel2`) leaves `a'`, `b'` in `ℚ⁴` with
the same inner products, and the three imaginary coordinates of the quaternion `conj(b') a'` have
squares that sum to `S² n`.  So `n` is a sum of three squares of rational numbers, which is impossible
for `n ≡ 7 (mod 8)` (`no_three_squares`).
-/

open Finset

namespace OLHCancel

open OLHDist

theorem sq_mod_eight (x : ℤ) : x * x % 8 = 0 ∨ x * x % 8 = 1 ∨ x * x % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨
      x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [Int.mul_emod, h] <;> norm_num

theorem sq_mod_eight_odd (x : ℤ) (hx : x % 2 = 1) : x * x % 8 = 1 := by
  have h : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [Int.mul_emod, h] <;> norm_num

theorem sq_mod_four (x : ℤ) : (x % 2 = 0 ∧ x * x % 4 = 0) ∨ (x % 2 = 1 ∧ x * x % 4 = 1) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩
  · exact Or.inr ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩
  · exact Or.inl ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩
  · exact Or.inr ⟨by omega, by rw [Int.mul_emod, h]; norm_num⟩

/-- A number `n ≡ 7 (mod 8)` is not a sum of three squares of rational numbers: `X² + Y² + Z² = n w²`
has no integer solution with `w ≠ 0`. -/
theorem no_three_squares {n : ℤ} (hn : n % 8 = 7) : ∀ (m : ℕ) (X Y Z w : ℤ), w.natAbs = m → w ≠ 0 →
    X * X + Y * Y + Z * Z = n * (w * w) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X Y Z w hm hw h
    by_cases hodd : w % 2 = 1
    · have h1 := sq_mod_eight_odd w hodd
      have h2 : n * (w * w) % 8 = 7 := by rw [Int.mul_emod, hn, h1]; norm_num
      have hX := sq_mod_eight X
      have hY := sq_mod_eight Y
      have hZ := sq_mod_eight Z
      rw [← h] at h2
      omega
    · obtain ⟨w', rfl⟩ : ∃ w', w = 2 * w' := ⟨w / 2, by omega⟩
      have e4 : n * (2 * w' * (2 * w')) = 4 * (n * (w' * w')) := by ring
      have h4 : (X * X + Y * Y + Z * Z) % 4 = 0 := by rw [h, e4]; omega
      have hX := sq_mod_four X
      have hY := sq_mod_four Y
      have hZ := sq_mod_four Z
      obtain ⟨X', rfl⟩ : ∃ X', X = 2 * X' := ⟨X / 2, by omega⟩
      obtain ⟨Y', rfl⟩ : ∃ Y', Y = 2 * Y' := ⟨Y / 2, by omega⟩
      obtain ⟨Z', rfl⟩ : ∃ Z', Z = 2 * Z' := ⟨Z / 2, by omega⟩
      have h' : X' * X' + Y' * Y' + Z' * Z' = n * (w' * w') := by
        have e5 : 4 * (X' * X' + Y' * Y' + Z' * Z') = 4 * (n * (w' * w')) := by linear_combination h
        linarith
      have hw' : w' ≠ 0 := by rintro rfl; exact hw (by norm_num)
      have hlt : w'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        have hpos := Int.natAbs_pos.mpr hw'
        rw [h2]; omega
      exact ih _ hlt X' Y' Z' w' rfl hw' h'

theorem dot_four (x y : ℕ → ℚ) : dot 4 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  unfold dot
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]

/-- **Theorem 1 (b), the class `n ≡ 7 (mod 8)`.**  No orthogonal Latin hypercube has `n` runs and `n − 3`
columns. -/
theorem no_olh_seven_mod_eight_three {n : ℕ} (h8 : n % 8 = 7) (rows : List (List ℤ)) :
    ¬ OLH.IsOLH n (n - 3) rows := by
  intro h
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
  have hxx : ∀ l, l < n - 3 → ∀ l', l' < n - 3 →
      dot (n + 1) (xq l) (xq l') = if l = l' then S else 0 := by
    intro l hl' l' hl''
    rw [dot_succ, hxn l, zero_mul, add_zero]
    have := horth l (mem_range.mpr hl') l' (mem_range.mpr hl'')
    have e : dot n (xq l) (xq l') = ((∑ i ∈ range n, ent rows i l * ent rows i l' : ℤ) : ℚ) := by
      rw [hxq]; unfold dot; push_cast; rfl
    rw [e, this, hS]
    split_ifs <;> simp
  have hx1 : ∀ l, l < n - 3 → dot (n + 1) (xq l) one = 0 := by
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
  have e2 : 4 + (n - 3) = 4 * M := by omega
  obtain ⟨a', b', ha', hb', hab'⟩ := cancel2 (n - 3) 4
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
  rw [e2, dot_smul, dot_quat, hLq, ← hM, h11, dot_four] at ha'
  rw [e2, dot_smul, dot_quat, hLq, ← hM, hll, dot_four] at hb'
  rw [e2, dot_smul, dot_quat, hLq, ← hM, h1l, dot_four] at hab'
  -- the quaternion conj(b') a'
  obtain ⟨c1, hc1⟩ : ∃ c : ℚ, c = b' 0 * a' 1 - b' 1 * a' 0 - b' 2 * a' 3 + b' 3 * a' 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℚ, c = b' 0 * a' 2 + b' 1 * a' 3 - b' 2 * a' 0 - b' 3 * a' 1 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : ℚ, c = b' 0 * a' 3 - b' 1 * a' 2 + b' 2 * a' 1 - b' 3 * a' 0 := ⟨_, rfl⟩
  have hkey : c1 * c1 + c2 * c2 + c3 * c3 = S * S * (n : ℚ) := by
    rw [hc1, hc2, hc3]
    linear_combination (a' 0 * a' 0 + a' 1 * a' 1 + a' 2 * a' 2 + a' 3 * a' 3) * hb' + S * ha'
      - (a' 0 * b' 0 + a' 1 * b' 1 + a' 2 * b' 2 + a' 3 * b' 3) * hab'
  rw [hS] at hkey
  -- integers
  have d1 := Rat.mul_den_eq_num c1
  have d2 := Rat.mul_den_eq_num c2
  have d3 := Rat.mul_den_eq_num c3
  have hQ : ((c1.num * (c2.den : ℤ) * (c3.den : ℤ) * (c1.num * (c2.den : ℤ) * (c3.den : ℤ))
        + c2.num * (c1.den : ℤ) * (c3.den : ℤ) * (c2.num * (c1.den : ℤ) * (c3.den : ℤ))
        + c3.num * (c1.den : ℤ) * (c2.den : ℤ) * (c3.num * (c1.den : ℤ) * (c2.den : ℤ)) : ℤ) : ℚ)
      = (((n : ℤ) * (colN n * (c1.den : ℤ) * (c2.den : ℤ) * (c3.den : ℤ)
          * (colN n * (c1.den : ℤ) * (c2.den : ℤ) * (c3.den : ℤ))) : ℤ) : ℚ) := by
    push_cast
    rw [← d1, ← d2, ← d3]
    linear_combination ((c1.den : ℚ) * (c2.den : ℚ) * (c3.den : ℚ)) ^ 2 * hkey
  have hZ := (Int.cast_inj (α := ℚ)).mp hQ
  have hw0 : colN n * (c1.den : ℤ) * (c2.den : ℤ) * (c3.den : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hSpos.ne' (by exact_mod_cast c1.den_ne_zero))
      (by exact_mod_cast c2.den_ne_zero)) (by exact_mod_cast c3.den_ne_zero)
  exact no_three_squares (n := (n : ℤ)) (by omega) _ _ _ _ _ rfl hw0 hZ

end OLHCancel
