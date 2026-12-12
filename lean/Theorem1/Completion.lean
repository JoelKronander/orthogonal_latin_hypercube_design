import Mathlib.Data.Rat.Lemmas
import Theorem1.Cancellation

/-!
# The completion lemma of Section 3

Let `n = 4M + r` and let `S = S(n)` be the squared length of a column.  By Lagrange's theorem `S` is a
sum of four squares, and the quaternion vectors, put into the `M` blocks of four among the first `4M`
coordinates, are mutually orthogonal with squared length `S`.  With the last `r` coordinate vectors they
are an orthogonal basis of `ℚ^n`.  Reflections turn this basis onto the columns of a design, one at a
time, and the vectors that are orthogonal to the columns are combinations of the basis vectors that are
left.

Here this is done in the coordinates of that basis.  `lay` writes a vector in them (times `S` for the
quaternion vectors), with the `r` coordinates that are left over first.  The inner product of `ℚ^n`
becomes `wdot S r`, which has weight `S` on the first `r` coordinates, up to the factor `S`
(`wdot_lay`).  `wcancelF` removes the columns one at a time by reflections, keeping the inner products
of the other vectors.  The result is `completion_rat`: vectors `a j` that are orthogonal to `k ≤ 4M`
columns have the inner products of vectors with `r + 4M − k` coordinates under `wdot S r`.

Only two properties of the columns are used: they are mutually orthogonal with squared length `S`
(and, for the all-ones vector, they sum to zero).

* `completion_vec`, `completion`: the all-ones vector, so `S n = S (c₀² + … ) + (c_r² + …)`, which is the
  equation `n = (sum of r squares) + S (sum of 4M − k squares)` of the paper;
* `completion_pair_vec`, `completion_pair`: for `r = 3` and `4M + 1 = n − 2` columns, the last column
  and the all-ones vector give two orthogonal vectors of `ℚ³` with squared lengths `S` and `n`.
-/

open Finset

namespace OLHCancel

open OLHDist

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

theorem dot_three (x y : ℕ → ℚ) : dot 3 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  unfold dot
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]

/-! ## The inner product in the coordinates of the basis -/

/-- The inner product of the first `m` coordinates, with weight `c` on the coordinates below `r`. -/
def wdot (c : ℚ) (r m : ℕ) (x y : ℕ → ℚ) : ℚ :=
  ∑ t ∈ range m, (if t < r then c else 1) * (x t * y t)

theorem wdot_succ (c : ℚ) {r m : ℕ} (h : r ≤ m) (x y : ℕ → ℚ) :
    wdot c r (m + 1) x y = wdot c r m x y + x m * y m := by
  unfold wdot; rw [sum_range_succ, ite_eq_right (not_lt.mpr h), one_mul]

theorem wdot_smul (c : ℚ) (r m : ℕ) (e f : ℚ) (x y : ℕ → ℚ) :
    wdot c r m (fun t => e * x t) (fun t => f * y t) = e * f * wdot c r m x y := by
  unfold wdot; rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)

/-- The first `r` coordinates have weight `c`, the others weight 1. -/
theorem wdot_split (c : ℚ) (r m : ℕ) (x y : ℕ → ℚ) :
    wdot c r (r + m) x y = c * dot r x y + ∑ t ∈ range m, x (r + t) * y (r + t) := by
  unfold wdot dot
  rw [sum_range_add, mul_sum]
  congr 1
  · exact sum_congr rfl (fun t ht => by rw [ite_eq_left (mem_range.mp ht)])
  · exact sum_congr rfl (fun t _ => by rw [ite_eq_right (by omega), one_mul])

theorem wdot_zero (c : ℚ) (m : ℕ) (x y : ℕ → ℚ) : wdot c 0 m x y = dot m x y := by
  unfold wdot dot
  exact sum_congr rfl (fun t _ => by rw [ite_eq_right (Nat.not_lt_zero t), one_mul])

/-- A vector with one non-zero coordinate, the last. -/
theorem wdot_single (c : ℚ) {r m : ℕ} (h : r ≤ m) (f y : ℕ → ℚ) (e : ℚ)
    (hf : ∀ t, f t = if t = m then e else 0) : wdot c r (m + 1) f y = e * y m := by
  rw [wdot_succ c h, hf m, ite_eq_left rfl]
  have h0 : wdot c r m f y = 0 := by
    unfold wdot
    apply sum_eq_zero
    intro t ht
    rw [hf t, ite_eq_right (ne_of_lt (mem_range.mp ht)), zero_mul, mul_zero]
  rw [h0, zero_add]

/-- The reflection in the hyperplane orthogonal to `d`, for the inner product `wdot`. -/
def wrefl (c : ℚ) (r m : ℕ) (d x : ℕ → ℚ) : ℕ → ℚ :=
  fun t => x t - 2 * wdot c r m x d / wdot c r m d d * d t

/-- A reflection keeps inner products. -/
theorem wdot_wrefl (c : ℚ) (r m : ℕ) (d x y : ℕ → ℚ) (hd : wdot c r m d d ≠ 0) :
    wdot c r m (wrefl c r m d x) (wrefl c r m d y) = wdot c r m x y := by
  have e : ∀ t, (if t < r then c else 1) * (wrefl c r m d x t * wrefl c r m d y t) =
      (if t < r then c else 1) * (x t * y t)
        - 2 * wdot c r m y d / wdot c r m d d * ((if t < r then c else 1) * (x t * d t))
        - 2 * wdot c r m x d / wdot c r m d d * ((if t < r then c else 1) * (y t * d t))
        + 2 * wdot c r m x d / wdot c r m d d * (2 * wdot c r m y d / wdot c r m d d)
          * ((if t < r then c else 1) * (d t * d t)) := by
    intro t; unfold wrefl; ring
  have e2 : wdot c r m (wrefl c r m d x) (wrefl c r m d y) =
      wdot c r m x y - 2 * wdot c r m y d / wdot c r m d d * wdot c r m x d
        - 2 * wdot c r m x d / wdot c r m d d * wdot c r m y d
        + 2 * wdot c r m x d / wdot c r m d d * (2 * wdot c r m y d / wdot c r m d d)
          * wdot c r m d d := by
    show ∑ t ∈ range m, (if t < r then c else 1) * (wrefl c r m d x t * wrefl c r m d y t) = _
    rw [sum_congr rfl (fun t _ => e t), sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum]
    rfl
  rw [e2]
  field_simp
  ring

/-- **The step of the completion lemma**, for a family of `r` vectors: `k` vectors that are orthonormal
for `wdot` are turned onto the last `k` coordinate vectors by reflections, one at a time, and the
vectors that are orthogonal to them keep their inner products. -/
theorem wcancelF (c : ℚ) (rr r k : ℕ) : ∀ (p : ℕ), rr ≤ p → ∀ (v : ℕ → ℕ → ℚ) (a : ℕ → ℕ → ℚ),
    (∀ i, i < k → ∀ j, j < k → wdot c rr (p + k) (v i) (v j) = if i = j then 1 else 0) →
    (∀ i, i < k → ∀ j, j < r → wdot c rr (p + k) (v i) (a j) = 0) →
    ∃ a' : ℕ → ℕ → ℚ, ∀ j, j < r → ∀ j', j' < r →
      wdot c rr p (a' j) (a' j') = wdot c rr (p + k) (a j) (a j') := by
  induction k with
  | zero => intro p _ v a _ _; exact ⟨a, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    intro p hp v a hv ha
    obtain ⟨m, hm⟩ : ∃ m, m = p + k := ⟨_, rfl⟩
    have hrm : rr ≤ m := by omega
    have hm1 : p + (k + 1) = m + 1 := by omega
    rw [hm1] at hv ha ⊢
    obtain ⟨u, hu⟩ : ∃ u, u = v k := ⟨_, rfl⟩
    have huu : wdot c rr (m + 1) u u = 1 := by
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
    have h1 : wdot c rr m u u = 1 - u m * u m := by
      have := wdot_succ c hrm u u
      linarith
    have h2 : wdot c rr (m + 1) d d = 2 * (1 - ε * u m) := by
      have e1 : wdot c rr m d d = wdot c rr m u u :=
        sum_congr rfl (fun t ht => by rw [hd_lt t ht])
      rw [wdot_succ c hrm, e1, hd_m, h1]
      linear_combination hεε
    have h3 : wdot c rr (m + 1) u d = 1 - ε * u m := by
      have e1 : wdot c rr m u d = wdot c rr m u u :=
        sum_congr rfl (fun t ht => by rw [hd_lt t ht])
      rw [wdot_succ c hrm, e1, hd_m, h1]
      ring
    have hne : 1 - ε * u m ≠ 0 := by
      rw [hε]
      by_cases hum : u m = 1
      · rw [ite_eq_left hum, hum]; norm_num
      · rw [ite_eq_right hum]
        intro h0
        apply hum
        linarith
    have hdd0 : wdot c rr (m + 1) d d ≠ 0 := by rw [h2]; exact mul_ne_zero (by norm_num) hne
    -- the reflection takes `u` to `ε e_m`
    have hτu : ∀ t, wrefl c rr (m + 1) d u t = if t = m then ε else 0 := by
      intro t
      have e1 : 2 * (1 - ε * u m) / (2 * (1 - ε * u m)) = 1 := div_self (mul_ne_zero (by norm_num) hne)
      have e2 : d t = u t - (if t = m then ε else 0) := by rw [hd]
      unfold wrefl
      rw [h3, h2, e1, e2]
      ring
    -- so a vector orthogonal to `u` gets last coordinate 0
    have hlast : ∀ x : ℕ → ℚ, wdot c rr (m + 1) u x = 0 → wrefl c rr (m + 1) d x m = 0 := by
      intro x hx
      have e1 := wdot_wrefl c rr (m + 1) d u x hdd0
      rw [hx, wdot_single c hrm _ _ ε hτu] at e1
      rcases mul_eq_zero.mp e1 with e2 | e2
      · exact absurd e2 hε0
      · exact e2
    have hdrop : ∀ x y : ℕ → ℚ, wdot c rr (m + 1) u x = 0 →
        wdot c rr m (wrefl c rr (m + 1) d x) (wrefl c rr (m + 1) d y) = wdot c rr (m + 1) x y := by
      intro x y hx
      have e1 := wdot_wrefl c rr (m + 1) d x y hdd0
      rw [wdot_succ c hrm, hlast x hx, zero_mul, add_zero] at e1
      exact e1
    have hvk : ∀ i, i < k → wdot c rr (m + 1) u (v i) = 0 := by
      intro i hi
      have := hv k (Nat.lt_succ_self k) i (Nat.lt_succ_of_lt hi)
      rw [ite_eq_right (by omega)] at this
      rw [hu]; exact this
    have hak : ∀ j, j < r → wdot c rr (m + 1) u (a j) = 0 := by
      intro j hj; rw [hu]; exact ha k (Nat.lt_succ_self k) j hj
    obtain ⟨a', ha'⟩ := ih p hp (fun i => wrefl c rr (m + 1) d (v i))
      (fun j => wrefl c rr (m + 1) d (a j))
      (fun i hi j hj => by
        rw [← hm, hdrop (v i) (v j) (hvk i hi)]
        exact hv i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
      (fun i hi j hj => by
        rw [← hm, hdrop (v i) (a j) (hvk i hi)]
        exact ha i (Nat.lt_succ_of_lt hi) j hj)
    refine ⟨a', fun j hj j' hj' => ?_⟩
    rw [ha' j hj j' hj', ← hm, hdrop (a j) (a j') (hak j hj)]

/-! ## The coordinates of the basis -/

/-- The coordinates of a vector of `ℚ^(4M + r)` in the basis of the completion lemma: first its last
`r` coordinates, then the quaternion map of its first `4M` coordinates. -/
def lay (α β γ δ : ℚ) (M r : ℕ) (x : ℕ → ℚ) : ℕ → ℚ :=
  fun t => if t < r then x (4 * M + t) else quat α β γ δ x (t - r)

theorem lay_lt (α β γ δ : ℚ) (M : ℕ) {r t : ℕ} (h : t < r) (x : ℕ → ℚ) :
    lay α β γ δ M r x t = x (4 * M + t) := by
  show (if t < r then x (4 * M + t) else quat α β γ δ x (t - r)) = _
  rw [ite_eq_left h]

theorem lay_add (α β γ δ : ℚ) (M r t : ℕ) (x : ℕ → ℚ) :
    lay α β γ δ M r x (r + t) = quat α β γ δ x t := by
  show (if r + t < r then x (4 * M + (r + t)) else quat α β γ δ x (r + t - r)) = _
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- In these coordinates the inner product of `ℚ^(4M + r)` is `wdot S r`, up to the factor `S`. -/
theorem wdot_lay (α β γ δ S : ℚ) (hL : α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 = S) (M r : ℕ) (x y : ℕ → ℚ) :
    wdot S r (r + 4 * M) (lay α β γ δ M r x) (lay α β γ δ M r y) = S * dot (4 * M + r) x y := by
  rw [wdot_split, dot_split]
  have e1 : dot r (lay α β γ δ M r x) (lay α β γ δ M r y)
      = ∑ t ∈ range r, x (4 * M + t) * y (4 * M + t) :=
    sum_congr rfl (fun t ht => by rw [lay_lt _ _ _ _ _ (mem_range.mp ht), lay_lt _ _ _ _ _ (mem_range.mp ht)])
  have e2 : ∑ t ∈ range (4 * M), lay α β γ δ M r x (r + t) * lay α β γ δ M r y (r + t)
      = dot (4 * M) (quat α β γ δ x) (quat α β γ δ y) :=
    sum_congr rfl (fun t _ => by rw [lay_add, lay_add])
  rw [e1, e2, dot_quat, hL]
  ring

/-- **The completion lemma for rational vectors.**  Let `n = 4M + r`, and let `x l`, `l < k`, with
`k ≤ 4M`, be mutually orthogonal vectors with `n` rational coordinates and squared length `S`.  Let
`a j`, `j < s`, be vectors that are orthogonal to them.  Then there are vectors `c j` with `r + 4M − k`
coordinates whose inner products under `wdot S r` are `S` times those of the `a j`. -/
theorem completion_rat {n k r M s : ℕ} (hn : 2 ≤ n) (hM : n = 4 * M + r) (hk : k ≤ 4 * M)
    (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < k → ∀ l', l' < k →
      dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (a : ℕ → ℕ → ℚ) (hxa : ∀ l, l < k → ∀ j, j < s → dot n (x l) (a j) = 0) :
    ∃ c : ℕ → ℕ → ℚ, ∀ j, j < s → ∀ j', j' < s →
      wdot ((colN n : ℤ) : ℚ) r (r + 4 * M - k) (c j) (c j')
        = ((colN n : ℤ) : ℚ) * dot n (a j) (a j') := by
  have hSpos : (0 : ℤ) < colN n := colN_pos n hn
  obtain ⟨S, hS⟩ : ∃ S : ℚ, S = ((colN n : ℤ) : ℚ) := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := by rw [hS]; exact_mod_cast hSpos.ne'
  obtain ⟨α, β, γ, δ, hL⟩ := Nat.sum_four_squares (colN n).toNat
  have hLq : (α : ℚ) ^ 2 + (β : ℚ) ^ 2 + (γ : ℚ) ^ 2 + (δ : ℚ) ^ 2 = S := by
    have e1 : (((colN n).toNat : ℤ)) = colN n := Int.toNat_of_nonneg hSpos.le
    have e2 : ((α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 : ℕ) : ℤ) = colN n := by rw [hL, e1]
    rw [hS, ← e2]; push_cast; ring
  rw [← hS]
  have e2 : r + 4 * M - k + k = r + 4 * M := by omega
  have G : ∀ (e f : ℚ) (u v : ℕ → ℚ), wdot S r (r + 4 * M - k + k)
      (fun t => e * lay α β γ δ M r u t) (fun t => f * lay α β γ δ M r v t)
        = e * f * (S * dot n u v) := by
    intro e f u v
    rw [e2, wdot_smul, wdot_lay _ _ _ _ _ hLq, ← hM]
  obtain ⟨c, hc⟩ := wcancelF S r s k (r + 4 * M - k) (by omega)
    (fun l t => S⁻¹ * lay α β γ δ M r (x l) t) (fun j t => (1 : ℚ) * lay α β γ δ M r (a j) t)
    (fun l hl l' hl' => by
      rw [G, hxx l hl l' hl', ← hS]
      split_ifs
      · field_simp
      · simp)
    (fun l hl j hj => by rw [G, hxa l hl j hj]; simp)
  refine ⟨c, fun j hj j' hj' => ?_⟩
  rw [hc j hj j' hj', G]
  ring

/-- The all-ones vector. -/
def ones : ℕ → ℚ := fun _ => 1

theorem dot_ones (n : ℕ) (x : ℕ → ℚ) : dot n x ones = ∑ i ∈ range n, x i :=
  sum_congr rfl (fun _ _ => mul_one _)

theorem dot_ones_ones (n : ℕ) : dot n ones ones = (n : ℚ) := by
  rw [dot_ones]
  show ∑ _ ∈ range n, (1 : ℚ) = n
  simp

/-- **The completion lemma, the all-ones vector.**  Let `n = 4M + r`, and let `k ≤ 4M` vectors with `n`
rational coordinates be mutually orthogonal, have squared length `S` and sum to zero.  Then
`S n = S (c₀² + … + c_(r−1)²) + (c_r² + … )` with `r + 4M − k` rational numbers `c_i`: dividing the last
`4M − k` of them by `S` gives the equation of the paper,
`n = (sum of r squares) + S (sum of 4M − k squares)`. -/
theorem completion_vec {n k r M : ℕ} (hn : 2 ≤ n) (hM : n = 4 * M + r) (hk : k ≤ 4 * M)
    (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < k → ∀ l', l' < k →
      dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (hx1 : ∀ l, l < k → ∑ i ∈ range n, x l i = 0) :
    ∃ c : ℕ → ℚ, wdot ((colN n : ℤ) : ℚ) r (r + 4 * M - k) c c = ((colN n : ℤ) : ℚ) * n := by
  obtain ⟨c, hc⟩ := completion_rat (s := 1) hn hM hk x hxx (fun _ => ones)
    (fun l hl _ _ => by rw [dot_ones, hx1 l hl])
  refine ⟨c 0, ?_⟩
  rw [hc 0 (by norm_num) 0 (by norm_num), dot_ones_ones]

/-- **The completion lemma for `r = 3` and `n − 2` columns.**  Let `n = 4M + 3`, and let `4M + 1` vectors
with `n` rational coordinates be mutually orthogonal, have squared length `S` and sum to zero.  Then
there are two orthogonal vectors `g` and `g'` of `ℚ³` with `g · g = n` and `g' · g' = S`: the
coordinates of the all-ones vector and of the last column in the three basis vectors that are left. -/
theorem completion_pair_vec {n M : ℕ} (hn : 2 ≤ n) (hM : n = 4 * M + 3) (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < 4 * M + 1 → ∀ l', l' < 4 * M + 1 →
      dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (hx1 : ∀ l, l < 4 * M + 1 → ∑ i ∈ range n, x l i = 0) :
    ∃ g g' : ℕ → ℚ, dot 3 g g = (n : ℚ) ∧ dot 3 g' g' = ((colN n : ℤ) : ℚ) ∧ dot 3 g g' = 0 := by
  have hSpos : (0 : ℤ) < colN n := colN_pos n hn
  have hS0 : ((colN n : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hSpos.ne'
  obtain ⟨a, ha0, ha1⟩ : ∃ a : ℕ → ℕ → ℚ, a 0 = ones ∧ a 1 = x (4 * M) :=
    ⟨fun j => if j = 0 then ones else x (4 * M), rfl, rfl⟩
  obtain ⟨c, hc⟩ := completion_rat (s := 2) (k := 4 * M) hn hM (le_refl _) x
    (fun l hl l' hl' => hxx l (by omega) l' (by omega)) a
    (fun l hl j hj => by
      rcases j with _ | j
      · rw [ha0, dot_ones, hx1 l (by omega)]
      · obtain rfl : j = 0 := by omega
        rw [ha1, hxx l (by omega) (4 * M) (by omega), ite_eq_right (by omega)])
  have e3 : 3 + 4 * M - 4 * M = 3 + 0 := by omega
  have key : ∀ j, j < 2 → ∀ j', j' < 2 → dot 3 (c j) (c j') = dot n (a j) (a j') := by
    intro j hj j' hj'
    have h := hc j hj j' hj'
    rw [e3, wdot_split, sum_range_zero, add_zero] at h
    exact mul_left_cancel₀ hS0 h
  refine ⟨c 0, c 1, ?_, ?_, ?_⟩
  · rw [key 0 (by norm_num) 0 (by norm_num), ha0, dot_ones_ones]
  · rw [key 1 (by norm_num) 1 (by norm_num), ha1, hxx (4 * M) (by omega) (4 * M) (by omega), ite_eq_left rfl]
  · rw [key 0 (by norm_num) 1 (by norm_num), ha0, ha1, dot_comm, dot_ones, hx1 (4 * M) (by omega)]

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

/-- **The completion lemma for a design**, the all-ones vector: see `completion_vec`. -/
theorem completion {n k r M : ℕ} (hn : 2 ≤ n) (hM : n = 4 * M + r) (hk : k ≤ 4 * M)
    {rows : List (List ℤ)} (h : OLH.IsOLH n k rows) :
    ∃ c : ℕ → ℚ, wdot ((colN n : ℤ) : ℚ) r (r + 4 * M - k) c c = ((colN n : ℤ) : ℚ) * n := by
  obtain ⟨x, hxx, hx1⟩ := olh_vectors h
  exact completion_vec hn hM hk x hxx hx1

/-- **The completion lemma for a design**, `r = 3` and `n − 2` columns: see `completion_pair_vec`. -/
theorem completion_pair {n M : ℕ} (hn : 2 ≤ n) (hM : n = 4 * M + 3)
    {rows : List (List ℤ)} (h : OLH.IsOLH n (4 * M + 1) rows) :
    ∃ g g' : ℕ → ℚ, dot 3 g g = (n : ℚ) ∧ dot 3 g' g' = ((colN n : ℤ) : ℚ) ∧ dot 3 g g' = 0 := by
  obtain ⟨x, hxx, hx1⟩ := olh_vectors h
  exact completion_pair_vec hn hM x hxx hx1

end OLHCancel
