import Mathlib.Tactic.IntervalCases
import Theorem1.ThreeSquares

/-!
# Theorem 1 (b) for `n ≡ 5 (mod 8)`

See `no_olh_five_mod_eight_two` at the end of the file.
-/

open Finset

namespace OLHCancel

open OLHDist

/-- **Cancellation** for a family of `r` vectors: all their inner products are kept. -/
theorem cancelF (r k : ℕ) : ∀ (p : ℕ) (v : ℕ → ℕ → ℚ) (a : ℕ → ℕ → ℚ),
    (∀ i, i < k → ∀ j, j < k → dot (p + k) (v i) (v j) = if i = j then 1 else 0) →
    (∀ i, i < k → ∀ j, j < r → dot (p + k) (v i) (a j) = 0) →
    ∃ a' : ℕ → ℕ → ℚ, ∀ j, j < r → ∀ j', j' < r → dot p (a' j) (a' j') = dot (p + k) (a j) (a j') := by
  induction k with
  | zero => intro p v a _ _; exact ⟨a, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    intro p v a hv ha
    obtain ⟨m, hm⟩ : ∃ m, m = p + k := ⟨_, rfl⟩
    have hm1 : p + (k + 1) = m + 1 := by omega
    rw [hm1] at hv ha ⊢
    obtain ⟨u, hu⟩ : ∃ u, u = v k := ⟨_, rfl⟩
    have huu : dot (m + 1) u u = 1 := by
      have := hv k (Nat.lt_succ_self k) k (Nat.lt_succ_self k)
      rw [ite_eq_left rfl] at this
      rw [hu]; exact this
    -- the sign `ε` and the direction `d = u − ε e_m` of the reflection
    obtain ⟨ε, hε⟩ : ∃ ε : ℚ, ε = if u m = 1 then -1 else 1 := ⟨_, rfl⟩
    have hεε : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
    have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hεε; norm_num at hεε
    obtain ⟨d, hd⟩ : ∃ d : ℕ → ℚ, d = fun t => u t - (if t = m then ε else 0) := ⟨_, rfl⟩
    have hd_lt : ∀ t ∈ range m, d t = u t := by
      intro t ht
      rw [hd]
      show u t - (if t = m then ε else 0) = u t
      rw [ite_eq_right (ne_of_lt (mem_range.mp ht)), sub_zero]
    have hd_m : d m = u m - ε := by
      rw [hd]
      show u m - (if m = m then ε else 0) = u m - ε
      rw [ite_eq_left rfl]
    have h1 : dot m u u = 1 - u m * u m := by
      have := dot_succ m u u
      linarith
    have h2 : dot (m + 1) d d = 2 * (1 - ε * u m) := by
      have e1 : dot m d d = dot m u u := sum_congr rfl (fun t ht => by rw [hd_lt t ht])
      rw [dot_succ, e1, hd_m, h1]
      linear_combination hεε
    have h3 : dot (m + 1) u d = 1 - ε * u m := by
      have e1 : dot m u d = dot m u u := sum_congr rfl (fun t ht => by rw [hd_lt t ht])
      rw [dot_succ, e1, hd_m, h1]
      ring
    have hne : 1 - ε * u m ≠ 0 := by
      rw [hε]
      by_cases hum : u m = 1
      · rw [ite_eq_left hum, hum]; norm_num
      · rw [ite_eq_right hum]
        intro h0
        apply hum
        linarith
    have hdd0 : dot (m + 1) d d ≠ 0 := by rw [h2]; exact mul_ne_zero (by norm_num) hne
    -- the reflection takes `u` to `ε e_m`
    have hτu : ∀ t, refl (m + 1) d u t = if t = m then ε else 0 := by
      intro t
      have e1 : 2 * (1 - ε * u m) / (2 * (1 - ε * u m)) = 1 := div_self (mul_ne_zero (by norm_num) hne)
      have e2 : d t = u t - (if t = m then ε else 0) := by rw [hd]
      unfold refl
      rw [h3, h2, e1, e2]
      ring
    -- so a vector orthogonal to `u` gets last coordinate 0
    have hlast : ∀ x : ℕ → ℚ, dot (m + 1) u x = 0 → refl (m + 1) d x m = 0 := by
      intro x hx
      have e1 := dot_refl (m + 1) d u x hdd0
      rw [hx, dot_single m _ _ ε hτu] at e1
      rcases mul_eq_zero.mp e1 with e2 | e2
      · exact absurd e2 hε0
      · exact e2
    have hdrop : ∀ x y : ℕ → ℚ, dot (m + 1) u x = 0 →
        dot m (refl (m + 1) d x) (refl (m + 1) d y) = dot (m + 1) x y := by
      intro x y hx
      have e1 := dot_refl (m + 1) d x y hdd0
      rw [dot_succ, hlast x hx, zero_mul, add_zero] at e1
      exact e1
    have hvk : ∀ i, i < k → dot (m + 1) u (v i) = 0 := by
      intro i hi
      have := hv k (Nat.lt_succ_self k) i (Nat.lt_succ_of_lt hi)
      rw [ite_eq_right (by omega)] at this
      rw [hu]; exact this
    have hak : ∀ j, j < r → dot (m + 1) u (a j) = 0 := by
      intro j hj; rw [hu]; exact ha k (Nat.lt_succ_self k) j hj
    obtain ⟨a', ha'⟩ := ih p (fun i => refl (m + 1) d (v i)) (fun j => refl (m + 1) d (a j))
      (fun i hi j hj => by
        rw [← hm, hdrop (v i) (v j) (hvk i hi)]
        exact hv i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
      (fun i hi j hj => by
        rw [← hm, hdrop (v i) (a j) (hvk i hi)]
        exact ha i (Nat.lt_succ_of_lt hi) j hj)
    refine ⟨a', fun j hj j' hj' => ?_⟩
    rw [ha' j hj j' hj', ← hm, hdrop (a j) (a j') (hak j hj)]

theorem dot_comm (m : ℕ) (x y : ℕ → ℚ) : dot m x y = dot m y x :=
  sum_congr rfl (fun t _ => mul_comm _ _)

theorem dot_smul_right (m : ℕ) (e : ℚ) (x y : ℕ → ℚ) :
    dot m x (fun t => e * y t) = e * dot m x y := by
  unfold dot; rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)

theorem dot_split (n e : ℕ) (x y : ℕ → ℚ) :
    dot (n + e) x y = dot n x y + ∑ t ∈ range e, x (n + t) * y (n + t) := by
  unfold dot; rw [sum_range_add]

/-- The coordinate vector with a 1 in position `q`. -/
def ind (q : ℕ) : ℕ → ℚ := fun i => if i = q then 1 else 0

theorem ind_self (q : ℕ) : ind q q = 1 := by
  show (if q = q then (1 : ℚ) else 0) = 1
  rw [if_pos rfl]

theorem ind_ne {q i : ℕ} (h : i ≠ q) : ind q i = 0 := by
  show (if i = q then (1 : ℚ) else 0) = 0
  rw [if_neg h]

theorem dot_ind (m q : ℕ) (x : ℕ → ℚ) (hq : q < m) : dot m x (ind q) = x q := by
  unfold dot
  rw [sum_eq_single q]
  · rw [ind_self, mul_one]
  · intro b _ hb; rw [ind_ne hb, mul_zero]
  · intro h; exact absurd (mem_range.mpr hq) h

theorem dot_five (x y : ℕ → ℚ) :
    dot 5 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 := by
  unfold dot
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
    zero_add]

/-- A reflection that takes `u` to `±c` when both have the same squared length `N ≠ 0`; it keeps all
inner products and fixes every vector that is orthogonal to `u` and to `c`. -/
theorem align (m : ℕ) (u c : ℕ → ℚ) (N : ℚ) (hN : N ≠ 0) (hu : dot m u u = N) (hc : dot m c c = N) :
    ∃ (τ : (ℕ → ℚ) → (ℕ → ℚ)) (ε : ℚ), ε ≠ 0 ∧
      (∀ x y, dot m (τ x) (τ y) = dot m x y) ∧ (τ u = fun t => ε * c t) ∧
      (∀ z, dot m z u = 0 → dot m z c = 0 → τ z = z) := by
  obtain ⟨ε, hεε, hne⟩ : ∃ ε : ℚ, ε * ε = 1 ∧ N - ε * dot m u c ≠ 0 := by
    by_cases h : dot m u c = N
    · refine ⟨-1, by norm_num, ?_⟩
      rw [h]; intro h0; apply hN; linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro h0; apply h; linarith
  have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hεε; norm_num at hεε
  obtain ⟨d, hdt⟩ : ∃ d : ℕ → ℚ, ∀ t, d t = u t - ε * c t := ⟨fun t => u t - ε * c t, fun _ => rfl⟩
  have hzd : ∀ z : ℕ → ℚ, dot m z d = dot m z u - ε * dot m z c := by
    intro z
    unfold dot
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun t _ => by rw [hdt t]; ring)
  have hdd : dot m d d = 2 * (N - ε * dot m u c) := by
    have e : dot m d d = dot m u u - 2 * ε * dot m u c + ε * ε * dot m c c := by
      unfold dot
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun t _ => by rw [hdt t]; ring)
    rw [e, hu, hc, hεε]; ring
  have hud : dot m u d = N - ε * dot m u c := by rw [hzd u, hu]
  have hdd0 : dot m d d ≠ 0 := by rw [hdd]; exact mul_ne_zero (by norm_num) hne
  refine ⟨refl m d, ε, hε0, fun x y => dot_refl m d x y hdd0, ?_, ?_⟩
  · funext t
    have e1 : 2 * (N - ε * dot m u c) / (2 * (N - ε * dot m u c)) = 1 :=
      div_self (mul_ne_zero (by norm_num) hne)
    unfold refl
    rw [hud, hdd, e1, hdt t]
    ring
  · intro z hzu hzc
    funext t
    unfold refl
    rw [hzd z, hzu, hzc]
    simp

/-- For `n ≡ 5 (mod 8)` and `S ≡ 8 (mod 16)` the equation `y² + S x² = n w²` has no integer solution
with `w ≠ 0`. -/
theorem no_rep_five {n S : ℤ} (hn : n % 8 = 5) (hS : S % 16 = 8) :
    ∀ (m : ℕ) (X Y W : ℤ), W.natAbs = m → W ≠ 0 → Y * Y + S * (X * X) = n * (W * W) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X Y W hm hW h
    obtain ⟨σ, rfl⟩ : ∃ σ, S = 16 * σ + 8 := ⟨S / 16, by omega⟩
    have hY := sq_mod_eight Y
    by_cases hodd : W % 2 = 1
    · have h1 := sq_mod_eight_odd W hodd
      have h2 : n * (W * W) % 8 = 5 := by rw [Int.mul_emod, hn, h1]; norm_num
      have e8 : (16 * σ + 8) * (X * X) = 8 * ((2 * σ + 1) * (X * X)) := by ring
      rw [← h, e8] at h2
      omega
    · obtain ⟨W', rfl⟩ : ∃ W', W = 2 * W' := ⟨W / 2, by omega⟩
      have e4 : n * (2 * W' * (2 * W')) = 4 * (n * (W' * W')) := by ring
      have e8 : (16 * σ + 8) * (X * X) = 4 * ((4 * σ + 2) * (X * X)) := by ring
      have hY4 := sq_mod_four Y
      rw [e4, e8] at h
      obtain ⟨Y', rfl⟩ : ∃ Y', Y = 2 * Y' := ⟨Y / 2, by omega⟩
      have h' : Y' * Y' + (4 * σ + 2) * (X * X) = n * (W' * W') := by
        have e5 : 4 * (Y' * Y' + (4 * σ + 2) * (X * X)) = 4 * (n * (W' * W')) := by
          linear_combination h
        linarith
      have hW' : W' ≠ 0 := by rintro rfl; exact hW (by norm_num)
      have hlt : W'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        have hpos := Int.natAbs_pos.mpr hW'
        rw [h2]; omega
      by_cases hXodd : X % 2 = 1
      · have hX1 := sq_mod_eight_odd X hXodd
        have hY' := sq_mod_eight Y'
        have hW8 := sq_mod_eight W'
        have hσ : (4 * σ + 2) % 8 = 2 ∨ (4 * σ + 2) % 8 = 6 := by omega
        have hP : (4 * σ + 2) * (X * X) % 8 = 2 ∨ (4 * σ + 2) * (X * X) % 8 = 6 := by
          rcases hσ with e | e <;> rw [Int.mul_emod, e, hX1] <;> norm_num
        have hQ : n * (W' * W') % 8 = 0 ∨ n * (W' * W') % 8 = 5 ∨ n * (W' * W') % 8 = 4 := by
          rcases hW8 with e | e | e <;> rw [Int.mul_emod, hn, e] <;> norm_num
        rw [← h'] at hQ
        omega
      · obtain ⟨X', rfl⟩ : ∃ X', X = 2 * X' := ⟨X / 2, by omega⟩
        have h'' : Y' * Y' + (16 * σ + 8) * (X' * X') = n * (W' * W') := by linear_combination h'
        exact ih _ hlt X' Y' W' rfl hW' h''

/-- **Theorem 1 (b), the class `n ≡ 5 (mod 8)`.**  No orthogonal Latin hypercube has `n` runs and `n − 2`
columns. -/
theorem no_olh_five_mod_eight_two {n : ℕ} (h8 : n % 8 = 5) (rows : List (List ℤ)) :
    ¬ OLH.IsOLH n (n - 2) rows := by
  intro h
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
  have hXX : ∀ l, l < n - 2 → ∀ l', l' < n - 2 →
      dot (n + 3) (xq l) (xq l') = if l = l' then S else 0 := by
    intro l hl l' hl'
    rw [dot_split n 3, tail0 _ _ (hxz l), add_zero]
    have := horth l (mem_range.mpr hl) l' (mem_range.mpr hl')
    have e : dot n (xq l) (xq l') = ((∑ i ∈ range n, ent rows i l * ent rows i l' : ℤ) : ℚ) := by
      rw [hxq]; unfold dot; push_cast; rfl
    rw [e, this, hS]
    split_ifs <;> simp
  have hX1 : ∀ l, l < n - 2 → dot (n + 3) (xq l) one = 0 := by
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
  have e2 : 5 + (n - 2) = 4 * M := by omega
  obtain ⟨a', ha'⟩ := cancelF 4 (n - 2) 5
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
      A j' = (fun t => (1 : ℚ) * quat α β γ δ y t) → dot 5 (a' j) (a' j') = S * dot (n + 3) x y := by
    intro j j' x y hj hj' hx hy
    rw [ha' j hj j' hj', hx, hy, e2, dot_smul, dot_quat, hLq, ← hM]
    ring
  have g00 : dot 5 (a' 0) (a' 0) = S * n := by rw [G 0 0 _ _ (by norm_num) (by norm_num) hA0 hA0, h11]
  have g01 : dot 5 (a' 0) (a' 1) = 0 := by
    rw [G 0 1 _ _ (by norm_num) (by norm_num) hA0 hA1, h1I 0 (by norm_num), mul_zero]
  have g02 : dot 5 (a' 0) (a' 2) = 0 := by
    rw [G 0 2 _ _ (by norm_num) (by norm_num) hA0 hA2, h1I 1 (by norm_num), mul_zero]
  have g03 : dot 5 (a' 0) (a' 3) = 0 := by
    rw [G 0 3 _ _ (by norm_num) (by norm_num) hA0 hA3, h1I 2 (by norm_num), mul_zero]
  have g11 : dot 5 (a' 1) (a' 1) = S := by
    rw [G 1 1 _ _ (by norm_num) (by norm_num) hA1 hA1, hII 0 (by norm_num) 0 (by norm_num), if_pos rfl,
      mul_one]
  have g22 : dot 5 (a' 2) (a' 2) = S := by
    rw [G 2 2 _ _ (by norm_num) (by norm_num) hA2 hA2, hII 1 (by norm_num) 1 (by norm_num), if_pos rfl,
      mul_one]
  have g33 : dot 5 (a' 3) (a' 3) = S := by
    rw [G 3 3 _ _ (by norm_num) (by norm_num) hA3 hA3, hII 2 (by norm_num) 2 (by norm_num), if_pos rfl,
      mul_one]
  have g12 : dot 5 (a' 1) (a' 2) = 0 := by
    rw [G 1 2 _ _ (by norm_num) (by norm_num) hA1 hA2, hII 0 (by norm_num) 1 (by norm_num),
      if_neg (by norm_num), mul_zero]
  have g13 : dot 5 (a' 1) (a' 3) = 0 := by
    rw [G 1 3 _ _ (by norm_num) (by norm_num) hA1 hA3, hII 0 (by norm_num) 2 (by norm_num),
      if_neg (by norm_num), mul_zero]
  have g23 : dot 5 (a' 2) (a' 3) = 0 := by
    rw [G 2 3 _ _ (by norm_num) (by norm_num) hA2 hA3, hII 1 (by norm_num) 2 (by norm_num),
      if_neg (by norm_num), mul_zero]
  -- three fixed orthogonal vectors of squared length S in ℚ⁵
  obtain ⟨C1, c10, c11, c12, c13, c14⟩ : ∃ C : ℕ → ℚ,
      C 0 = 0 ∧ C 1 = -(β : ℚ) ∧ C 2 = (α : ℚ) ∧ C 3 = (δ : ℚ) ∧ C 4 = -(γ : ℚ) :=
    ⟨fun t => if t = 0 then 0 else if t = 1 then -(β : ℚ) else if t = 2 then (α : ℚ)
      else if t = 3 then (δ : ℚ) else -(γ : ℚ), rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨C2, c20, c21, c22, c23, c24⟩ : ∃ C : ℕ → ℚ,
      C 0 = 0 ∧ C 1 = -(γ : ℚ) ∧ C 2 = -(δ : ℚ) ∧ C 3 = (α : ℚ) ∧ C 4 = (β : ℚ) :=
    ⟨fun t => if t = 0 then 0 else if t = 1 then -(γ : ℚ) else if t = 2 then -(δ : ℚ)
      else if t = 3 then (α : ℚ) else (β : ℚ), rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨C3, c30, c31, c32, c33, c34⟩ : ∃ C : ℕ → ℚ,
      C 0 = 0 ∧ C 1 = -(δ : ℚ) ∧ C 2 = (γ : ℚ) ∧ C 3 = -(β : ℚ) ∧ C 4 = (α : ℚ) :=
    ⟨fun t => if t = 0 then 0 else if t = 1 then -(δ : ℚ) else if t = 2 then (γ : ℚ)
      else if t = 3 then -(β : ℚ) else (α : ℚ), rfl, rfl, rfl, rfl, rfl⟩
  have hC11 : dot 5 C1 C1 = S := by rw [dot_five, c10, c11, c12, c13, c14]; linear_combination hLq
  have hC22 : dot 5 C2 C2 = S := by rw [dot_five, c20, c21, c22, c23, c24]; linear_combination hLq
  have hC33 : dot 5 C3 C3 = S := by rw [dot_five, c30, c31, c32, c33, c34]; linear_combination hLq
  have hC12 : dot 5 C1 C2 = 0 := by
    rw [dot_five, c10, c11, c12, c13, c14, c20, c21, c22, c23, c24]; ring
  have hC13 : dot 5 C1 C3 = 0 := by
    rw [dot_five, c10, c11, c12, c13, c14, c30, c31, c32, c33, c34]; ring
  have hC23 : dot 5 C2 C3 = 0 := by
    rw [dot_five, c20, c21, c22, c23, c24, c30, c31, c32, c33, c34]; ring
  -- three reflections take a' 1, a' 2, a' 3 to ± C1, ± C2, ± C3
  obtain ⟨τ1, ε1, hε1, iso1, hτ1, _⟩ := align 5 (a' 1) C1 S hS0 g11 hC11
  have k1 : ∀ x, dot 5 x (a' 1) = 0 → dot 5 (τ1 x) C1 = 0 := by
    intro x hx
    have e := iso1 x (a' 1)
    rw [hτ1, dot_smul_right, hx] at e
    rcases mul_eq_zero.mp e with e' | e'
    · exact absurd e' hε1
    · exact e'
  have p2 : dot 5 (τ1 (a' 2)) C1 = 0 := k1 _ (by rw [dot_comm]; exact g12)
  have p3 : dot 5 (τ1 (a' 3)) C1 = 0 := k1 _ (by rw [dot_comm]; exact g13)
  have p0 : dot 5 (τ1 (a' 0)) C1 = 0 := k1 _ g01
  have n2 : dot 5 (τ1 (a' 2)) (τ1 (a' 2)) = S := by rw [iso1]; exact g22
  obtain ⟨τ2, ε2, hε2, iso2, hτ2, fix2⟩ := align 5 (τ1 (a' 2)) C2 S hS0 n2 hC22
  have f21 : τ2 C1 = C1 := fix2 C1 (by rw [dot_comm]; exact p2) hC12
  have k2 : ∀ x, dot 5 x (τ1 (a' 2)) = 0 → dot 5 (τ2 x) C2 = 0 := by
    intro x hx
    have e := iso2 x (τ1 (a' 2))
    rw [hτ2, dot_smul_right, hx] at e
    rcases mul_eq_zero.mp e with e' | e'
    · exact absurd e' hε2
    · exact e'
  have k2' : ∀ x, dot 5 x C1 = 0 → dot 5 (τ2 x) C1 = 0 := by
    intro x hx
    have e := iso2 x C1
    rw [f21, hx] at e
    exact e
  have q3a : dot 5 (τ2 (τ1 (a' 3))) C1 = 0 := k2' _ p3
  have q3b : dot 5 (τ2 (τ1 (a' 3))) C2 = 0 := k2 _ (by rw [iso1, dot_comm]; exact g23)
  have q0a : dot 5 (τ2 (τ1 (a' 0))) C1 = 0 := k2' _ p0
  have q0b : dot 5 (τ2 (τ1 (a' 0))) C2 = 0 := k2 _ (by rw [iso1]; exact g02)
  have n3 : dot 5 (τ2 (τ1 (a' 3))) (τ2 (τ1 (a' 3))) = S := by rw [iso2, iso1]; exact g33
  obtain ⟨τ3, ε3, hε3, iso3, hτ3, fix3⟩ := align 5 (τ2 (τ1 (a' 3))) C3 S hS0 n3 hC33
  have f31 : τ3 C1 = C1 := fix3 C1 (by rw [dot_comm]; exact q3a) hC13
  have f32 : τ3 C2 = C2 := fix3 C2 (by rw [dot_comm]; exact q3b) hC23
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℚ, z = τ3 (τ2 (τ1 (a' 0))) := ⟨_, rfl⟩
  have z1 : dot 5 z C1 = 0 := by
    have e := iso3 (τ2 (τ1 (a' 0))) C1
    rw [f31, q0a] at e
    rw [hz]; exact e
  have z2 : dot 5 z C2 = 0 := by
    have e := iso3 (τ2 (τ1 (a' 0))) C2
    rw [f32, q0b] at e
    rw [hz]; exact e
  have z3 : dot 5 z C3 = 0 := by
    have e := iso3 (τ2 (τ1 (a' 0))) (τ2 (τ1 (a' 3)))
    rw [hτ3, dot_smul_right, iso2, iso1, g03] at e
    rw [hz]
    rcases mul_eq_zero.mp e with e' | e'
    · exact absurd e' hε3
    · exact e'
  have zz : dot 5 z z = S * n := by rw [hz, iso3, iso2, iso1]; exact g00
  rw [dot_five, c10, c11, c12, c13, c14] at z1
  rw [dot_five, c20, c21, c22, c23, c24] at z2
  rw [dot_five, c30, c31, c32, c33, c34] at z3
  rw [dot_five] at zz
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = α * z 1 + β * z 2 + γ * z 3 + δ * z 4 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = z 0 := ⟨_, rfl⟩
  have hkey : y * y + S * (x * x) = S * S * (n : ℚ) := by
    rw [hy, hx]
    linear_combination S * zz + (z 1 * z 1 + z 2 * z 2 + z 3 * z 3 + z 4 * z 4) * hLq
      - (-(β : ℚ) * z 1 + α * z 2 + δ * z 3 - γ * z 4) * z1
      - (-(γ : ℚ) * z 1 - δ * z 2 + α * z 3 + β * z 4) * z2
      - (-(δ : ℚ) * z 1 + γ * z 2 - β * z 3 + α * z 4) * z3
  rw [hS] at hkey
  have d1 := Rat.mul_den_eq_num y
  have d2 := Rat.mul_den_eq_num x
  have hQ : ((y.num * (x.den : ℤ) * (y.num * (x.den : ℤ))
        + colN n * (x.num * (y.den : ℤ) * (x.num * (y.den : ℤ))) : ℤ) : ℚ)
      = (((n : ℤ) * (colN n * (y.den : ℤ) * (x.den : ℤ) * (colN n * (y.den : ℤ) * (x.den : ℤ))) : ℤ) : ℚ) := by
    push_cast
    rw [← d1, ← d2]
    linear_combination ((y.den : ℚ) * (x.den : ℚ)) ^ 2 * hkey
  have hZ := (Int.cast_inj (α := ℚ)).mp hQ
  have hW0 : colN n * (y.den : ℤ) * (x.den : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hSpos.ne' (by exact_mod_cast y.den_ne_zero)) (by exact_mod_cast x.den_ne_zero)
  have hS16 : colN n % 16 = 8 := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (n : ℤ) = 8 * t + 5 := ⟨(n : ℤ) / 8, by omega⟩
    have h3 := three_colN n
    rw [ht] at h3
    have e : 3 * colN n = 512 * (t * (t * t)) + 960 * (t * t) + 592 * t + 120 := by rw [h3]; ring
    omega
  exact no_rep_five (n := (n : ℤ)) (S := colN n) (by omega) hS16 _ _ _ _ rfl hW0 hZ

end OLHCancel
