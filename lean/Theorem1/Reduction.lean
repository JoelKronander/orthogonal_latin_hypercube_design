import Mathlib.Data.Rat.Lemmas
import Theorem1.Cancellation

/-!
# The reduction behind Theorem 1

`reduction`: let an orthogonal Latin hypercube with `n` runs and `k` columns exist, and let 4 divide
`n + r`.  Then there are `r + 1` mutually orthogonal vectors with `n + r − k` rational coordinates, the
first of squared length `S n` and the others of squared length `S`.

The proof uses of a design only that its columns are mutually orthogonal, have squared length `S` and sum
to zero (`olh_vectors`), so the lemma is proved for rational vectors with these properties
(`reduction_rat`).  Proof, as in Section 3 of the paper: add `r` coordinates, which are 0 for every
column; by Lagrange's theorem `S` is a sum of four squares, and the quaternion map `quat` on blocks of
four coordinates multiplies all inner products by `S`, so the images of the columns, divided by `S`, are
orthonormal; the images of the all-ones vector and of the `r` new coordinate vectors are orthogonal to
them; and `cancelF` removes the orthonormal vectors by reflections, keeping the inner products of the
others.

Every part of Theorem 1 except the statement on `n − 1` columns for odd `n` starts from this lemma:
`no_saturated_of_four_dvd` and `law_of_four_dvd` below (`r = 0`, with `n − 1` and with `n − 2` columns),
`Theorem1/ThreeSquares.lean` and `Theorem1/NineteenMod24.lean` (`r = 1`), `Theorem1/FiveModEight.lean`
and `Theorem1/ClassesMod24.lean` (`r = 3`).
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
  sum_congr rfl (fun _ _ => mul_comm _ _)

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
  rw [ite_eq_left rfl]

theorem ind_ne {q i : ℕ} (h : i ≠ q) : ind q i = 0 := by
  show (if i = q then (1 : ℚ) else 0) = 0
  rw [ite_eq_right h]

theorem dot_ind (m q : ℕ) (x : ℕ → ℚ) (hq : q < m) : dot m x (ind q) = x q := by
  unfold dot
  rw [sum_eq_single q]
  · rw [ind_self, mul_one]
  · intro b _ hb; rw [ind_ne hb, mul_zero]
  · intro h; exact absurd (mem_range.mpr hq) h

theorem dot_two (x y : ℕ → ℚ) : dot 2 x y = x 0 * y 0 + x 1 * y 1 := by
  unfold dot
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]

/-- **The reduction for rational vectors.**  Let `x l`, `l < k`, be vectors with `n` rational
coordinates that are mutually orthogonal, have squared length `S`, and whose coordinates sum to zero,
and let 4 divide `n + r`.  Then there are vectors `a' 0, …, a' r` with `n + r − k` rational coordinates
that are mutually orthogonal, with `a' 0 · a' 0 = S n` and `a' j · a' j = S` for `1 ≤ j ≤ r`.
Nothing else is used of a design. -/
theorem reduction_rat {n k r M : ℕ} (hn : 2 ≤ n) (hM : n + r = 4 * M) (hk : k ≤ n)
    (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < k → ∀ l', l' < k →
      dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (hx1 : ∀ l, l < k → ∑ i ∈ range n, x l i = 0) :
    ∃ a' : ℕ → ℕ → ℚ, ∀ j, j < r + 1 → ∀ j', j' < r + 1 →
      dot (n + r - k) (a' j) (a' j')
        = if j = j' then (if j = 0 then ((colN n : ℤ) : ℚ) * n else ((colN n : ℤ) : ℚ)) else 0 := by
  have hSpos : (0 : ℤ) < colN n := colN_pos n hn
  obtain ⟨S, hS⟩ : ∃ S : ℚ, S = ((colN n : ℤ) : ℚ) := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := by rw [hS]; exact_mod_cast hSpos.ne'
  obtain ⟨α, β, γ, δ, hL⟩ := Nat.sum_four_squares (colN n).toNat
  have hLq : (α : ℚ) ^ 2 + (β : ℚ) ^ 2 + (γ : ℚ) ^ 2 + (δ : ℚ) ^ 2 = S := by
    have e1 : (((colN n).toNat : ℤ)) = colN n := Int.toNat_of_nonneg hSpos.le
    have e2 : ((α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 : ℕ) : ℤ) = colN n := by rw [hL, e1]
    rw [hS, ← e2]; push_cast; ring
  -- the vectors with `r` more coordinates, which are 0
  obtain ⟨xq, hxq⟩ : ∃ xq : ℕ → ℕ → ℚ, xq = fun l i => if i < n then x l i else 0 := ⟨_, rfl⟩
  obtain ⟨one, hone⟩ : ∃ one : ℕ → ℚ, one = fun i => if i < n then 1 else 0 := ⟨_, rfl⟩
  have hxlt : ∀ l i, i < n → xq l i = x l i := by
    intro l i hi
    rw [hxq]
    show (if i < n then x l i else 0) = x l i
    rw [ite_eq_left hi]
  have hxz : ∀ l i, n ≤ i → xq l i = 0 := by
    intro l i hi
    rw [hxq]
    show (if i < n then x l i else 0) = 0
    rw [ite_eq_right (not_lt.mpr hi)]
  have ho : ∀ i, i < n → one i = 1 := by
    intro i hi
    rw [hone]
    show (if i < n then (1 : ℚ) else 0) = 1
    rw [ite_eq_left hi]
  have hoz : ∀ i, n ≤ i → one i = 0 := by
    intro i hi
    rw [hone]
    show (if i < n then (1 : ℚ) else 0) = 0
    rw [ite_eq_right (not_lt.mpr hi)]
  have tail0 : ∀ x y : ℕ → ℚ, (∀ i, n ≤ i → x i = 0) → ∑ t ∈ range r, x (n + t) * y (n + t) = 0 :=
    fun x y hx => sum_eq_zero (fun t _ => by rw [hx (n + t) (Nat.le_add_right n t), zero_mul])
  have hXX : ∀ l, l < k → ∀ l', l' < k →
      dot (n + r) (xq l) (xq l') = if l = l' then S else 0 := by
    intro l hl l' hl'
    rw [dot_split n r, tail0 _ _ (hxz l), add_zero]
    have e : dot n (xq l) (xq l') = dot n (x l) (x l') :=
      sum_congr rfl (fun i hi => by rw [hxlt l i (mem_range.mp hi), hxlt l' i (mem_range.mp hi)])
    rw [e, hxx l hl l' hl', hS]
  have hX1 : ∀ l, l < k → dot (n + r) (xq l) one = 0 := by
    intro l hl
    rw [dot_split n r, tail0 _ _ (hxz l), add_zero]
    have e : dot n (xq l) one = ∑ i ∈ range n, x l i :=
      sum_congr rfl (fun i hi => by rw [ho i (mem_range.mp hi), mul_one, hxlt l i (mem_range.mp hi)])
    rw [e, hx1 l hl]
  have h11 : dot (n + r) one one = (n : ℚ) := by
    rw [dot_split n r, tail0 _ _ hoz, add_zero]
    unfold dot
    rw [sum_congr rfl (fun i hi => by rw [ho i (mem_range.mp hi), mul_one])]
    simp
  have hXI : ∀ l j, j < r → dot (n + r) (xq l) (ind (n + j)) = 0 := by
    intro l j hj
    rw [dot_ind _ _ _ (by omega), hxz l _ (Nat.le_add_right n j)]
  have h1I : ∀ j, j < r → dot (n + r) one (ind (n + j)) = 0 := by
    intro j hj
    rw [dot_ind _ _ _ (by omega), hoz _ (Nat.le_add_right n j)]
  have hII : ∀ j, j < r → ∀ j', j' < r →
      dot (n + r) (ind (n + j)) (ind (n + j')) = if j = j' then 1 else 0 := by
    intro j hj j' hj'
    rw [dot_ind _ _ _ (by omega)]
    by_cases hjj : j = j'
    · subst hjj; rw [ind_self, ite_eq_left rfl]
    · rw [ind_ne (by omega), ite_eq_right hjj]
  -- the vectors that are carried through the cancellation
  obtain ⟨A, hA0, hAs⟩ : ∃ A : ℕ → ℕ → ℚ,
      A 0 = (fun t => (1 : ℚ) * quat α β γ δ one t) ∧
      ∀ j, A (j + 1) = (fun t => (1 : ℚ) * quat α β γ δ (ind (n + j)) t) :=
    ⟨fun j => if j = 0 then (fun t => (1 : ℚ) * quat α β γ δ one t)
      else (fun t => (1 : ℚ) * quat α β γ δ (ind (n + (j - 1))) t), rfl, fun j => by simp⟩
  have e2 : n + r - k + k = 4 * M := by omega
  obtain ⟨a', ha'⟩ := cancelF (r + 1) k (n + r - k)
    (fun l t => S⁻¹ * quat α β γ δ (xq l) t) A
    (fun l hl l' hl' => by
      rw [e2, dot_smul, dot_quat, hLq, ← hM, hXX l hl l' hl']
      split_ifs
      · field_simp
      · simp)
    (fun l hl j hj => by
      rcases j with _ | j
      · rw [hA0, e2, dot_smul, dot_quat, hLq, ← hM, hX1 l hl]; simp
      · rw [hAs j, e2, dot_smul, dot_quat, hLq, ← hM, hXI l j (by omega)]; simp)
  have G : ∀ x y : ℕ → ℚ, dot (4 * M) (fun t => (1 : ℚ) * quat α β γ δ x t)
      (fun t => (1 : ℚ) * quat α β γ δ y t) = S * dot (n + r) x y := by
    intro x y
    rw [dot_smul, dot_quat, hLq, ← hM]
    ring
  refine ⟨a', fun j hj j' hj' => ?_⟩
  rw [ha' j hj j' hj', e2, ← hS]
  rcases j with _ | j <;> rcases j' with _ | j'
  · rw [hA0, G, h11]; simp
  · rw [hA0, hAs j', G, h1I j' (by omega)]; simp
  · rw [hAs j, hA0, G, dot_comm, h1I j (by omega)]; simp
  · rw [hAs j, hAs j', G, hII j (by omega) j' (by omega)]
    by_cases e : j = j'
    · subst e; simp
    · simp [e]

/-- The columns of a design, as rational vectors: they are mutually orthogonal, have squared length
`S`, and sum to zero. -/
theorem olh_vectors {n k : ℕ} {rows : List (List ℤ)} (h : OLH.IsOLH n k rows) :
    ∃ x : ℕ → ℕ → ℚ,
      (∀ l, l < k → ∀ l', l' < k →
        dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0) ∧
      (∀ l, l < k → ∑ i ∈ range n, x l i = 0) := by
  have horth := olh_orth h
  have hsum := olh_sum h
  obtain ⟨xq, hxq⟩ : ∃ xq : ℕ → ℕ → ℚ, xq = fun l i => ((ent rows i l : ℤ) : ℚ) := ⟨_, rfl⟩
  refine ⟨xq, fun l hl l' hl' => ?_, fun l hl => ?_⟩
  · have := horth l (mem_range.mpr hl) l' (mem_range.mpr hl')
    have e : dot n (xq l) (xq l') = ((∑ i ∈ range n, ent rows i l * ent rows i l' : ℤ) : ℚ) := by
      rw [hxq]; unfold dot; push_cast; rfl
    rw [e, this]
    split_ifs <;> simp
  · have := hsum l (mem_range.mpr hl)
    have e : ∑ i ∈ range n, xq l i = ((∑ i ∈ range n, ent rows i l : ℤ) : ℚ) := by
      rw [hxq]; push_cast; rfl
    rw [e, this]; simp

/-- **The reduction.**  Let an OLH(n, k) exist and let 4 divide `n + r`.  Then there are vectors
`a' 0, …, a' r` with `n + r − k` rational coordinates that are mutually orthogonal, with
`a' 0 · a' 0 = S n` and `a' j · a' j = S` for `1 ≤ j ≤ r`. -/
theorem reduction {n k r M : ℕ} (hn : 2 ≤ n) (hM : n + r = 4 * M) (hk : k ≤ n)
    {rows : List (List ℤ)} (h : OLH.IsOLH n k rows) :
    ∃ a' : ℕ → ℕ → ℚ, ∀ j, j < r + 1 → ∀ j', j' < r + 1 →
      dot (n + r - k) (a' j) (a' j')
        = if j = j' then (if j = 0 then ((colN n : ℤ) : ℚ) * n else ((colN n : ℤ) : ℚ)) else 0 := by
  obtain ⟨x, hxx, hx1⟩ := olh_vectors h
  exact reduction_rat hn hM hk x hxx hx1

/-- **Theorem 1 (a) for rational vectors.**  If 4 divides `n` and there are `n − 2` vectors with `n`
rational coordinates that are mutually orthogonal, have squared length `S` and sum to zero, then
`3(n² − 1) = p² + q²` with rational `p` and `q`. -/
theorem rat_sq_add_sq_vec {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < n - 2 → ∀ l', l' < n - 2 →
      dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (hx1 : ∀ l, l < n - 2 → ∑ i ∈ range n, x l i = 0) :
    ∃ p q : ℚ, p * p + q * q = 3 * ((n : ℚ) * n - 1) := by
  obtain ⟨M, hM⟩ : ∃ M, n + 0 = 4 * M := ⟨n / 4, by omega⟩
  obtain ⟨a', ha'⟩ := reduction_rat (k := n - 2) (by omega) hM (by omega) x hxx hx1
  have h0 := ha' 0 (by norm_num) 0 (by norm_num)
  have e : n + 0 - (n - 2) = 2 := by omega
  rw [ite_eq_left rfl, ite_eq_left rfl, e, dot_two] at h0
  have h3Sq : 3 * ((colN n : ℤ) : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 - 1) := by
    exact_mod_cast three_colN n
  have hn0 : (n : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  refine ⟨3 * a' 0 0 / n, 3 * a' 0 1 / n, ?_⟩
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_iff (mul_ne_zero hn0 hn0)]
  linear_combination 9 * h0 + (3 * (n : ℚ)) * h3Sq

/-- **Theorem 1 (a), the rational form.**  If 4 divides `n` and an orthogonal Latin hypercube with `n`
runs and `n − 2` columns exists, then `3(n² − 1) = x² + y²` with rational `x` and `y`. -/
theorem rat_sq_add_sq {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) {rows : List (List ℤ)}
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ x y : ℚ, x * x + y * y = 3 * ((n : ℚ) * n - 1) := by
  obtain ⟨x, hxx, hx1⟩ := olh_vectors h
  exact rat_sq_add_sq_vec hn h4 x hxx hx1

/-- When 4 divides `n`, the number `3(n² − 1)` is 5 modulo 8, so it is not the square of a rational
number. -/
theorem not_sq_three_mul {n : ℕ} (h4 : n % 4 = 0) (p : ℚ) : p * p ≠ 3 * ((n : ℚ) * n - 1) := by
  intro hp
  have hsq : IsSquare (((3 * ((n : ℤ) * n - 1) : ℤ)) : ℚ) := ⟨p, by push_cast; exact hp.symm⟩
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hsq
  obtain ⟨M, rfl⟩ : ∃ M, n = 4 * M := ⟨n / 4, by omega⟩
  have h8 : (z * z) % 8 = 0 ∨ (z * z) % 8 = 1 ∨ (z * z) % 8 = 4 := by
    rw [Int.mul_emod]
    have h : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨ z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6
        ∨ z % 8 = 7 := by omega
    rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  have e : (3 * (((4 * M : ℕ) : ℤ) * ((4 * M : ℕ) : ℤ) - 1)) % 8 = 5 := by
    push_cast
    have e1 : 3 * (4 * (M : ℤ) * (4 * (M : ℤ)) - 1) = 8 * (6 * ((M : ℤ) * M)) - 3 := by ring
    rw [e1]
    omega
  rw [hz] at e
  omega

/-- **No `n − 1` columns when 4 divides `n`, for rational vectors.**  The reduction lemma with `r = 0`
gives a rational number `a` with `a² = Sn`, so `3(n² − 1) = (3a/n)²` would be a square. -/
theorem no_saturated_vec {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < n - 1 → ∀ l', l' < n - 1 →
      dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (hx1 : ∀ l, l < n - 1 → ∑ i ∈ range n, x l i = 0) : False := by
  obtain ⟨M, hM⟩ : ∃ M, n + 0 = 4 * M := ⟨n / 4, by omega⟩
  obtain ⟨a', ha'⟩ := reduction_rat (k := n - 1) (by omega) hM (by omega) x hxx hx1
  have h0 := ha' 0 (by norm_num) 0 (by norm_num)
  have e : n + 0 - (n - 1) = 1 := by omega
  rw [ite_eq_left rfl, ite_eq_left rfl, e] at h0
  have h1 : dot 1 (a' 0) (a' 0) = a' 0 0 * a' 0 0 := by unfold dot; simp
  rw [h1] at h0
  have h3Sq : 3 * ((colN n : ℤ) : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 - 1) := by
    exact_mod_cast three_colN n
  have hn0 : (n : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  refine not_sq_three_mul h4 (3 * a' 0 0 / n) ?_
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hn0 hn0)]
  linear_combination 9 * h0 + (3 * (n : ℚ)) * h3Sq

/-- **Theorem 1 (a), the bound.**  If 4 divides `n`, no orthogonal Latin hypercube with `n` runs has
`n − 1` columns. -/
theorem no_saturated_of_four_dvd {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) {rows : List (List ℤ)}
    (h : OLH.IsOLH n (n - 1) rows) : False := by
  obtain ⟨x, hxx, hx1⟩ := olh_vectors h
  exact no_saturated_vec hn h4 x hxx hx1

/-- A rational solution of `p² + q² = 3(n² − 1)` gives an integer solution of
`x² + y² = 3(n² − 1)z²` with `z ≠ 0`. -/
theorem law_of_rat (n : ℕ) {p q : ℚ} (hpq : p * p + q * q = 3 * ((n : ℚ) * n - 1)) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = 3 * ((n : ℤ) * n - 1) * (z * z) := by
  refine ⟨p.num * q.den, q.num * p.den, p.den * q.den, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast p.den_ne_zero) (by exact_mod_cast q.den_ne_zero)
  · have e1 := Rat.mul_den_eq_num p
    have e2 := Rat.mul_den_eq_num q
    have hQ : ((p.num * (q.den : ℤ) * (p.num * (q.den : ℤ)) + q.num * (p.den : ℤ) * (q.num * (p.den : ℤ)) : ℤ) : ℚ)
        = ((3 * ((n : ℤ) * (n : ℤ) - 1) * ((p.den : ℤ) * (q.den : ℤ) * ((p.den : ℤ) * (q.den : ℤ))) : ℤ) : ℚ) := by
      push_cast
      rw [← e1, ← e2]
      linear_combination ((p.den : ℚ) * (q.den : ℚ)) ^ 2 * hpq
    exact_mod_cast hQ

/-- **Theorem 1 (a), the equation.**  If 4 divides `n` and an orthogonal Latin hypercube with `n` runs
and `n − 2` columns exists, then `x² + y² = 3(n² − 1)z²` has an integer solution with `z ≠ 0`. -/
theorem law_of_four_dvd {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) {rows : List (List ℤ)}
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = 3 * ((n : ℤ) * n - 1) * (z * z) := by
  obtain ⟨p, q, hpq⟩ := rat_sq_add_sq hn h4 h
  exact law_of_rat n hpq

end OLHCancel
