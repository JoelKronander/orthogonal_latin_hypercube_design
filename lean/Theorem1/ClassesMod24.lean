import Mathlib.NumberTheory.LegendreSymbol.Basic
import Theorem1.FiveModEight
import Theorem1.SumOfTwoSquares

/-!
# Theorem 1 (b) for `n ≡ 13, 17, 21 (mod 24)`: no design with `n − 3` columns

As for `n ≡ 5 (mod 8)`, with one column less: `rep_three_cols` gives integers with
`Y² + S (X₁² + X₂²) = n W²`, `W ≠ 0`, for every `n ≡ 1 (mod 4)` with a design with `n − 3` columns.
`no_rep_prime` excludes this equation when a prime `q ≡ 3 (mod 4)` divides `n + 1` and divides `S` to an
odd power, by descent modulo `q`.  In the three classes such a prime exists.
-/

open Finset

namespace OLHCancel

open OLHDist

theorem dot_six (x y : ℕ → ℚ) :
    dot 6 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 := by
  unfold dot
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero, zero_add]

/-- A prime `q ≡ 3 (mod 4)` that divides `a² + b²` divides `a` and `b`. -/
theorem dvd_of_dvd_sq_add_sq {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {a b : ℤ}
    (h : (q : ℤ) ∣ a * a + b * b) : (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  have : Fact q.Prime := ⟨hq⟩
  have hb : (q : ℤ) ∣ b := by
    by_contra hb
    have hb' : ((b : ℤ) : ZMod q) ≠ 0 := fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp h0)
    have h0 : (((a * a + b * b : ℤ)) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h
    have e : ((a : ℤ) : ZMod q) ^ 2 = -((b : ℤ) : ZMod q) ^ 2 := by
      push_cast at h0
      linear_combination h0
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb' e hq4
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have ha2 : (q : ℤ) ∣ a * a := (dvd_add_left (Dvd.dvd.mul_left hb b)).mp h
  exact ⟨(hprime.dvd_or_dvd ha2).elim id id, hb⟩

/-- Let `q ≡ 3 (mod 4)` be a prime that divides `n + 1` and not `T`.  Then
`Y² + q^(2e+1) T (X₁² + X₂²) = n W²` has no integer solution with `W ≠ 0`. -/
theorem no_rep_prime {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {n : ℤ} (hn : (q : ℤ) ∣ n + 1)
    {T : ℤ} (hT : ¬ (q : ℤ) ∣ T) : ∀ (e m : ℕ) (X1 X2 Y W : ℤ), W.natAbs = m → W ≠ 0 →
      Y * Y + (q : ℤ) ^ (2 * e + 1) * T * (X1 * X1 + X2 * X2) = n * (W * W) → False := by
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq0 : (q : ℤ) ≠ 0 := hprime.ne_zero
  have key : ∀ (c X1 X2 Y W : ℤ), Y * Y + (q : ℤ) * c * (X1 * X1 + X2 * X2) = n * (W * W) →
      (q : ℤ) ∣ Y ∧ (q : ℤ) ∣ W := by
    intro c X1 X2 Y W h
    obtain ⟨t, ht⟩ := hn
    apply dvd_of_dvd_sq_add_sq hq hq4
    refine ⟨t * (W * W) - c * (X1 * X1 + X2 * X2), ?_⟩
    linear_combination h + (W * W) * ht
  intro e
  induction e with
  | zero =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro X1 X2 Y W hm hW h
      rw [show 2 * 0 + 1 = 1 from rfl, pow_one] at h
      obtain ⟨⟨Y', rfl⟩, ⟨W', rfl⟩⟩ := key T X1 X2 Y W h
      have hW' : W' ≠ 0 := by rintro rfl; exact hW (by simp)
      have h1 : T * (X1 * X1 + X2 * X2) = (q : ℤ) * (n * (W' * W') - Y' * Y') := by
        apply mul_left_cancel₀ hq0
        linear_combination h
      have h2 : (q : ℤ) ∣ X1 * X1 + X2 * X2 :=
        (hprime.dvd_or_dvd (⟨_, h1⟩ : (q : ℤ) ∣ T * (X1 * X1 + X2 * X2))).resolve_left hT
      obtain ⟨⟨X1', rfl⟩, ⟨X2', rfl⟩⟩ := dvd_of_dvd_sq_add_sq hq hq4 h2
      have h3 : Y' * Y' + (q : ℤ) ^ (2 * 0 + 1) * T * (X1' * X1' + X2' * X2') = n * (W' * W') := by
        rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
        apply mul_left_cancel₀ hq0
        linear_combination h1
      have hlt : W'.natAbs < m := by
        rw [← hm, Int.natAbs_mul, Int.natAbs_natCast]
        have h2' := hq.two_le
        have hpos := Int.natAbs_pos.mpr hW'
        nlinarith
      exact ih _ hlt X1' X2' Y' W' rfl hW' h3
  | succ e ihe =>
    intro m X1 X2 Y W _ hW h
    have e1 : (q : ℤ) ^ (2 * (e + 1) + 1) = (q : ℤ) * ((q : ℤ) * (q : ℤ) ^ (2 * e + 1)) := by ring
    rw [e1] at h
    obtain ⟨⟨Y', rfl⟩, ⟨W', rfl⟩⟩ :=
      key ((q : ℤ) * (q : ℤ) ^ (2 * e + 1) * T) X1 X2 Y W (by linear_combination h)
    have hW' : W' ≠ 0 := by rintro rfl; exact hW (by simp)
    have h3 : Y' * Y' + (q : ℤ) ^ (2 * e + 1) * T * (X1 * X1 + X2 * X2) = n * (W' * W') := by
      apply mul_left_cancel₀ (mul_ne_zero hq0 hq0)
      linear_combination h
    exact ihe _ X1 X2 Y' W' rfl hW' h3

/-- For `n ≡ 1 (mod 4)`: a design with `n − 3` columns gives integers with
`Y² + S (X₁² + X₂²) = n W²` and `W ≠ 0`. -/
theorem rep_three_cols {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 3) rows) :
    ∃ X1 X2 Y W : ℤ, W ≠ 0 ∧ Y * Y + colN n * (X1 * X1 + X2 * X2) = (n : ℤ) * (W * W) := by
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
  have hXX : ∀ l, l < n - 3 → ∀ l', l' < n - 3 →
      dot (n + 3) (xq l) (xq l') = if l = l' then S else 0 := by
    intro l hl l' hl'
    rw [dot_split n 3, tail0 _ _ (hxz l), add_zero]
    have := horth l (mem_range.mpr hl) l' (mem_range.mpr hl')
    have e : dot n (xq l) (xq l') = ((∑ i ∈ range n, ent rows i l * ent rows i l' : ℤ) : ℚ) := by
      rw [hxq]; unfold dot; push_cast; rfl
    rw [e, this, hS]
    split_ifs <;> simp
  have hX1 : ∀ l, l < n - 3 → dot (n + 3) (xq l) one = 0 := by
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
  have e2 : 6 + (n - 3) = 4 * M := by omega
  obtain ⟨a', ha'⟩ := cancelF 4 (n - 3) 6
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
      A j' = (fun t => (1 : ℚ) * quat α β γ δ y t) → dot 6 (a' j) (a' j') = S * dot (n + 3) x y := by
    intro j j' x y hj hj' hx hy
    rw [ha' j hj j' hj', hx, hy, e2, dot_smul, dot_quat, hLq, ← hM]
    ring
  have g00 : dot 6 (a' 0) (a' 0) = S * n := by rw [G 0 0 _ _ (by norm_num) (by norm_num) hA0 hA0, h11]
  have g01 : dot 6 (a' 0) (a' 1) = 0 := by
    rw [G 0 1 _ _ (by norm_num) (by norm_num) hA0 hA1, h1I 0 (by norm_num), mul_zero]
  have g02 : dot 6 (a' 0) (a' 2) = 0 := by
    rw [G 0 2 _ _ (by norm_num) (by norm_num) hA0 hA2, h1I 1 (by norm_num), mul_zero]
  have g03 : dot 6 (a' 0) (a' 3) = 0 := by
    rw [G 0 3 _ _ (by norm_num) (by norm_num) hA0 hA3, h1I 2 (by norm_num), mul_zero]
  have g11 : dot 6 (a' 1) (a' 1) = S := by
    rw [G 1 1 _ _ (by norm_num) (by norm_num) hA1 hA1, hII 0 (by norm_num) 0 (by norm_num), if_pos rfl,
      mul_one]
  have g22 : dot 6 (a' 2) (a' 2) = S := by
    rw [G 2 2 _ _ (by norm_num) (by norm_num) hA2 hA2, hII 1 (by norm_num) 1 (by norm_num), if_pos rfl,
      mul_one]
  have g33 : dot 6 (a' 3) (a' 3) = S := by
    rw [G 3 3 _ _ (by norm_num) (by norm_num) hA3 hA3, hII 2 (by norm_num) 2 (by norm_num), if_pos rfl,
      mul_one]
  have g12 : dot 6 (a' 1) (a' 2) = 0 := by
    rw [G 1 2 _ _ (by norm_num) (by norm_num) hA1 hA2, hII 0 (by norm_num) 1 (by norm_num),
      if_neg (by norm_num), mul_zero]
  have g13 : dot 6 (a' 1) (a' 3) = 0 := by
    rw [G 1 3 _ _ (by norm_num) (by norm_num) hA1 hA3, hII 0 (by norm_num) 2 (by norm_num),
      if_neg (by norm_num), mul_zero]
  have g23 : dot 6 (a' 2) (a' 3) = 0 := by
    rw [G 2 3 _ _ (by norm_num) (by norm_num) hA2 hA3, hII 1 (by norm_num) 2 (by norm_num),
      if_neg (by norm_num), mul_zero]
  -- three fixed orthogonal vectors of squared length S in ℚ⁵
  obtain ⟨C1, c10, c11, c12, c13, c14, c15⟩ : ∃ C : ℕ → ℚ,
      C 0 = 0 ∧ C 1 = 0 ∧ C 2 = -(β : ℚ) ∧ C 3 = (α : ℚ) ∧ C 4 = (δ : ℚ) ∧ C 5 = -(γ : ℚ) :=
    ⟨fun t => if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -(β : ℚ) else if t = 3 then (α : ℚ) else if t = 4 then (δ : ℚ) else -(γ : ℚ),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨C2, c20, c21, c22, c23, c24, c25⟩ : ∃ C : ℕ → ℚ,
      C 0 = 0 ∧ C 1 = 0 ∧ C 2 = -(γ : ℚ) ∧ C 3 = -(δ : ℚ) ∧ C 4 = (α : ℚ) ∧ C 5 = (β : ℚ) :=
    ⟨fun t => if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -(γ : ℚ) else if t = 3 then -(δ : ℚ) else if t = 4 then (α : ℚ) else (β : ℚ),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨C3, c30, c31, c32, c33, c34, c35⟩ : ∃ C : ℕ → ℚ,
      C 0 = 0 ∧ C 1 = 0 ∧ C 2 = -(δ : ℚ) ∧ C 3 = (γ : ℚ) ∧ C 4 = -(β : ℚ) ∧ C 5 = (α : ℚ) :=
    ⟨fun t => if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -(δ : ℚ) else if t = 3 then (γ : ℚ) else if t = 4 then -(β : ℚ) else (α : ℚ),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hC11 : dot 6 C1 C1 = S := by rw [dot_six, c10, c11, c12, c13, c14, c15]; linear_combination hLq
  have hC22 : dot 6 C2 C2 = S := by rw [dot_six, c20, c21, c22, c23, c24, c25]; linear_combination hLq
  have hC33 : dot 6 C3 C3 = S := by rw [dot_six, c30, c31, c32, c33, c34, c35]; linear_combination hLq
  have hC12 : dot 6 C1 C2 = 0 := by rw [dot_six, c10, c11, c12, c13, c14, c15, c20, c21, c22, c23, c24, c25]; ring
  have hC13 : dot 6 C1 C3 = 0 := by rw [dot_six, c10, c11, c12, c13, c14, c15, c30, c31, c32, c33, c34, c35]; ring
  have hC23 : dot 6 C2 C3 = 0 := by rw [dot_six, c20, c21, c22, c23, c24, c25, c30, c31, c32, c33, c34, c35]; ring
  -- three reflections take a' 1, a' 2, a' 3 to ± C1, ± C2, ± C3
  obtain ⟨τ1, ε1, hε1, iso1, hτ1, _⟩ := align 6 (a' 1) C1 S hS0 g11 hC11
  have k1 : ∀ x, dot 6 x (a' 1) = 0 → dot 6 (τ1 x) C1 = 0 := by
    intro x hx
    have e := iso1 x (a' 1)
    rw [hτ1, dot_smul_right, hx] at e
    rcases mul_eq_zero.mp e with e' | e'
    · exact absurd e' hε1
    · exact e'
  have p2 : dot 6 (τ1 (a' 2)) C1 = 0 := k1 _ (by rw [dot_comm]; exact g12)
  have p3 : dot 6 (τ1 (a' 3)) C1 = 0 := k1 _ (by rw [dot_comm]; exact g13)
  have p0 : dot 6 (τ1 (a' 0)) C1 = 0 := k1 _ g01
  have n2 : dot 6 (τ1 (a' 2)) (τ1 (a' 2)) = S := by rw [iso1]; exact g22
  obtain ⟨τ2, ε2, hε2, iso2, hτ2, fix2⟩ := align 6 (τ1 (a' 2)) C2 S hS0 n2 hC22
  have f21 : τ2 C1 = C1 := fix2 C1 (by rw [dot_comm]; exact p2) hC12
  have k2 : ∀ x, dot 6 x (τ1 (a' 2)) = 0 → dot 6 (τ2 x) C2 = 0 := by
    intro x hx
    have e := iso2 x (τ1 (a' 2))
    rw [hτ2, dot_smul_right, hx] at e
    rcases mul_eq_zero.mp e with e' | e'
    · exact absurd e' hε2
    · exact e'
  have k2' : ∀ x, dot 6 x C1 = 0 → dot 6 (τ2 x) C1 = 0 := by
    intro x hx
    have e := iso2 x C1
    rw [f21, hx] at e
    exact e
  have q3a : dot 6 (τ2 (τ1 (a' 3))) C1 = 0 := k2' _ p3
  have q3b : dot 6 (τ2 (τ1 (a' 3))) C2 = 0 := k2 _ (by rw [iso1, dot_comm]; exact g23)
  have q0a : dot 6 (τ2 (τ1 (a' 0))) C1 = 0 := k2' _ p0
  have q0b : dot 6 (τ2 (τ1 (a' 0))) C2 = 0 := k2 _ (by rw [iso1]; exact g02)
  have n3 : dot 6 (τ2 (τ1 (a' 3))) (τ2 (τ1 (a' 3))) = S := by rw [iso2, iso1]; exact g33
  obtain ⟨τ3, ε3, hε3, iso3, hτ3, fix3⟩ := align 6 (τ2 (τ1 (a' 3))) C3 S hS0 n3 hC33
  have f31 : τ3 C1 = C1 := fix3 C1 (by rw [dot_comm]; exact q3a) hC13
  have f32 : τ3 C2 = C2 := fix3 C2 (by rw [dot_comm]; exact q3b) hC23
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℚ, z = τ3 (τ2 (τ1 (a' 0))) := ⟨_, rfl⟩
  have z1 : dot 6 z C1 = 0 := by
    have e := iso3 (τ2 (τ1 (a' 0))) C1
    rw [f31, q0a] at e
    rw [hz]; exact e
  have z2 : dot 6 z C2 = 0 := by
    have e := iso3 (τ2 (τ1 (a' 0))) C2
    rw [f32, q0b] at e
    rw [hz]; exact e
  have z3 : dot 6 z C3 = 0 := by
    have e := iso3 (τ2 (τ1 (a' 0))) (τ2 (τ1 (a' 3)))
    rw [hτ3, dot_smul_right, iso2, iso1, g03] at e
    rw [hz]
    rcases mul_eq_zero.mp e with e' | e'
    · exact absurd e' hε3
    · exact e'
  have zz : dot 6 z z = S * n := by rw [hz, iso3, iso2, iso1]; exact g00
  rw [dot_six, c10, c11, c12, c13, c14, c15] at z1
  rw [dot_six, c20, c21, c22, c23, c24, c25] at z2
  rw [dot_six, c30, c31, c32, c33, c34, c35] at z3
  rw [dot_six] at zz
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = α * z 2 + β * z 3 + γ * z 4 + δ * z 5 := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x : ℚ, x = z 0 := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x : ℚ, x = z 1 := ⟨_, rfl⟩
  have hkey : y * y + S * (x0 * x0 + x1 * x1) = S * S * (n : ℚ) := by
    rw [hy, hx0, hx1]
    linear_combination S * zz + (z 2 * z 2 + z 3 * z 3 + z 4 * z 4 + z 5 * z 5) * hLq
      - (-(β : ℚ) * z 2 + α * z 3 + δ * z 4 - γ * z 5) * z1
      - (-(γ : ℚ) * z 2 - δ * z 3 + α * z 4 + β * z 5) * z2
      - (-(δ : ℚ) * z 2 + γ * z 3 - β * z 4 + α * z 5) * z3
  rw [hS] at hkey
  have d0 := Rat.mul_den_eq_num y
  have d1 := Rat.mul_den_eq_num x0
  have d2 := Rat.mul_den_eq_num x1
  refine ⟨x0.num * (y.den : ℤ) * (x1.den : ℤ), x1.num * (y.den : ℤ) * (x0.den : ℤ),
    y.num * (x0.den : ℤ) * (x1.den : ℤ), colN n * (y.den : ℤ) * (x0.den : ℤ) * (x1.den : ℤ), ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hSpos.ne' (by exact_mod_cast y.den_ne_zero))
      (by exact_mod_cast x0.den_ne_zero)) (by exact_mod_cast x1.den_ne_zero)
  · have hQ : (((y.num * (x0.den : ℤ) * (x1.den : ℤ)) * (y.num * (x0.den : ℤ) * (x1.den : ℤ))
          + colN n * ((x0.num * (y.den : ℤ) * (x1.den : ℤ)) * (x0.num * (y.den : ℤ) * (x1.den : ℤ))
            + (x1.num * (y.den : ℤ) * (x0.den : ℤ)) * (x1.num * (y.den : ℤ) * (x0.den : ℤ))) : ℤ) : ℚ)
        = (((n : ℤ) * ((colN n * (y.den : ℤ) * (x0.den : ℤ) * (x1.den : ℤ))
            * (colN n * (y.den : ℤ) * (x0.den : ℤ) * (x1.den : ℤ))) : ℤ) : ℚ) := by
      push_cast
      rw [← d0, ← d1, ← d2]
      linear_combination ((y.den : ℚ) * (x0.den : ℚ) * (x1.den : ℚ)) ^ 2 * hkey
    exact (Int.cast_inj (α := ℚ)).mp hQ

/-- No design with `n − 3` columns when `S = Q R`, `Q ≡ 3 (mod 4)` divides `n + 1`, and no prime
`q ≡ 3 (mod 4)` that divides `n + 1` divides `R`. -/
theorem no_olh_three_of_factor {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) {Q : ℕ} {R : ℤ}
    (hQ4 : Q % 4 = 3) (hQn : (Q : ℤ) ∣ (n : ℤ) + 1) (hS : colN n = (Q : ℤ) * R)
    (hR : ∀ q : ℕ, q.Prime → q % 4 = 3 → (q : ℤ) ∣ (n : ℤ) + 1 → ¬ (q : ℤ) ∣ R)
    (rows : List (List ℤ)) : ¬ OLH.IsOLH n (n - 3) rows := by
  obtain ⟨q, e, w, hq, hq4, hQe, hw⟩ := OLHForms.exists_prime_three_mod_four Q hQ4
  have hqQ : (q : ℤ) ∣ (Q : ℤ) := by
    rw [hQe]; push_cast; exact Dvd.intro ((q : ℤ) ^ (2 * e) * w) (by ring)
  have hqn : (q : ℤ) ∣ (n : ℤ) + 1 := dvd_trans hqQ hQn
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hSq : colN n = (q : ℤ) ^ (2 * e + 1) * ((w : ℤ) * R) := by rw [hS, hQe]; push_cast; ring
  have hT : ¬ (q : ℤ) ∣ (w : ℤ) * R := by
    intro hd
    rcases hprime.dvd_or_dvd hd with h1 | h1
    · exact hw (by exact_mod_cast h1)
    · exact hR q hq hq4 hqn h1
  intro h
  obtain ⟨X1, X2, Y, W, hW, hrep⟩ := rep_three_cols h4 hn5 rows h
  rw [hSq] at hrep
  exact no_rep_prime hq hq4 hqn hT e _ X1 X2 Y W rfl hW hrep

/-- A prime `q ≡ 3 (mod 4)` that divides `n + 1` divides neither 2, nor a divisor of `n`, nor a divisor
of `n − 1`. -/
theorem not_dvd_aux {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {n : ℤ} (hqn : (q : ℤ) ∣ n + 1) :
    ¬ (q : ℤ) ∣ 2 ∧ (∀ d c : ℤ, d * c = n → ¬ (q : ℤ) ∣ d) ∧ (∀ d c : ℤ, d * c = n - 1 → ¬ (q : ℤ) ∣ d) := by
  have h2 : ¬ (q : ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  have h1 : ¬ (q : ℤ) ∣ 1 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  refine ⟨h2, fun d c hdc hd => ?_, fun d c hdc hd => ?_⟩
  · have hn' : (q : ℤ) ∣ n := by rw [← hdc]; exact Dvd.dvd.mul_right hd c
    apply h1
    have := dvd_sub hqn hn'
    simpa using this
  · have hn' : (q : ℤ) ∣ n - 1 := by rw [← hdc]; exact Dvd.dvd.mul_right hd c
    apply h2
    have := dvd_sub hqn hn'
    have e : n + 1 - (n - 1) = 2 := by ring
    rwa [e] at this

/-- **Theorem 1 (b), the classes `n ≡ 13, 17, 21 (mod 24)`.**  No orthogonal Latin hypercube has `n`
runs and `n − 3` columns. -/
theorem no_olh_plus_three {n : ℕ} (h : n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 21)
    (rows : List (List ℤ)) : ¬ OLH.IsOLH n (n - 3) rows := by
  have h3 := three_colN n
  rcases h with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 24 * t + 13 := ⟨n / 24, by omega⟩
    refine no_olh_three_of_factor (Q := 12 * t + 7) (R := 8 * ((24 * t + 13 : ℕ) : ℤ) * (2 * (t : ℤ) + 1))
      (by omega) (by omega) (by omega) ⟨2, by push_cast; ring⟩ ?_ ?_ rows
    · apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]; push_cast; ring
    · intro q hq hq4 hqn hd
      obtain ⟨n2, nn, nm⟩ := not_dvd_aux hq hq4 hqn
      have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      rcases hprime.dvd_or_dvd hd with h1 | h1
      · rcases hprime.dvd_or_dvd h1 with h1 | h1
        · have e : (8 : ℤ) = 2 * (2 * 2) := by norm_num
          rw [e] at h1
          rcases hprime.dvd_or_dvd h1 with h1 | h1
          · exact n2 h1
          · rcases hprime.dvd_or_dvd h1 with h1 | h1 <;> exact n2 h1
        · exact nn _ 1 (mul_one _) h1
      · exact nm _ 12 (by push_cast; ring) h1
  · obtain ⟨t, rfl⟩ : ∃ t, n = 24 * t + 17 := ⟨n / 24, by omega⟩
    refine no_olh_three_of_factor (Q := 4 * t + 3) (R := 16 * ((24 * t + 17 : ℕ) : ℤ) * (3 * (t : ℤ) + 2))
      (by omega) (by omega) (by omega) ⟨6, by push_cast; ring⟩ ?_ ?_ rows
    · apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]; push_cast; ring
    · intro q hq hq4 hqn hd
      obtain ⟨n2, nn, nm⟩ := not_dvd_aux hq hq4 hqn
      have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      rcases hprime.dvd_or_dvd hd with h1 | h1
      · rcases hprime.dvd_or_dvd h1 with h1 | h1
        · have e : (16 : ℤ) = 2 * (2 * (2 * 2)) := by norm_num
          rw [e] at h1
          rcases hprime.dvd_or_dvd h1 with h1 | h1
          · exact n2 h1
          · rcases hprime.dvd_or_dvd h1 with h1 | h1
            · exact n2 h1
            · rcases hprime.dvd_or_dvd h1 with h1 | h1 <;> exact n2 h1
        · exact nn _ 1 (mul_one _) h1
      · exact nm _ 8 (by push_cast; ring) h1
  · obtain ⟨t, rfl⟩ : ∃ t, n = 24 * t + 21 := ⟨n / 24, by omega⟩
    refine no_olh_three_of_factor (Q := 12 * t + 11) (R := 8 * (8 * (t : ℤ) + 7) * (6 * (t : ℤ) + 5))
      (by omega) (by omega) (by omega) ⟨2, by push_cast; ring⟩ ?_ ?_ rows
    · apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]; push_cast; ring
    · intro q hq hq4 hqn hd
      obtain ⟨n2, nn, nm⟩ := not_dvd_aux hq hq4 hqn
      have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      rcases hprime.dvd_or_dvd hd with h1 | h1
      · rcases hprime.dvd_or_dvd h1 with h1 | h1
        · have e : (8 : ℤ) = 2 * (2 * 2) := by norm_num
          rw [e] at h1
          rcases hprime.dvd_or_dvd h1 with h1 | h1
          · exact n2 h1
          · rcases hprime.dvd_or_dvd h1 with h1 | h1 <;> exact n2 h1
        · exact nn _ 3 (by push_cast; ring) h1
      · exact nm _ 4 (by push_cast; ring) h1

end OLHCancel
