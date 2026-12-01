import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import OLH.Entries

/-!
# Theorem 1 (a): the proof of Section 3

Let 4 divide `n` and let `X` be an orthogonal Latin hypercube with `n` runs and `n − 2` columns, in the
integer scaling, so that every column has squared length `S = n(n² − 1)/3`.

1. `S = α² + β² + γ² + δ²` (Lagrange, `Nat.sum_four_squares` of Mathlib).  The map `quat`, which acts on
   each block of four coordinates by the matrix of the quaternion `α + βi + γj + δk`, multiplies every
   inner product by `S` (`dot_quat`).
2. So the `n − 2` vectors `quat x_l / S` are orthonormal, and `a = 3 quat(1)/n` is orthogonal to them
   and has `a · a = 3(n² − 1)`.
3. `cancel`: if `v_1, …, v_k` in `ℚ^(p+k)` are orthonormal and `a` is orthogonal to them, then some `a'`
   in `ℚ^p` has `a' · a' = a · a`.  One step: a reflection takes `v_k` to plus or minus the last
   coordinate vector, and then the other vectors have last coordinate 0.
4. With `p = 2`: `3(n² − 1) = x² + y²` with rational `x` and `y` (`law_of_four_dvd`).

No invariant of quadratic forms is used.
-/

open Finset

namespace OLHCancel

/-- The inner product of the first `m` coordinates. -/
def dot (m : ℕ) (x y : ℕ → ℚ) : ℚ := ∑ t ∈ range m, x t * y t

theorem dot_succ (m : ℕ) (x y : ℕ → ℚ) : dot (m + 1) x y = dot m x y + x m * y m := by
  unfold dot; rw [sum_range_succ]

theorem dot_smul (m : ℕ) (c e : ℚ) (x y : ℕ → ℚ) :
    dot m (fun t => c * x t) (fun t => e * y t) = c * e * dot m x y := by
  unfold dot; rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)

/-- A vector with one non-zero coordinate, the last. -/
theorem dot_single (m : ℕ) (f y : ℕ → ℚ) (c : ℚ) (hf : ∀ t, f t = if t = m then c else 0) :
    dot (m + 1) f y = c * y m := by
  rw [dot_succ, hf m, ite_eq_left rfl]
  have h0 : dot m f y = 0 := by
    unfold dot
    apply sum_eq_zero
    intro t ht
    rw [hf t, ite_eq_right (ne_of_lt (mem_range.mp ht)), zero_mul]
  rw [h0, zero_add]

/-! ## Reflections -/

/-- The reflection in the hyperplane orthogonal to `d`. -/
def refl (m : ℕ) (d x : ℕ → ℚ) : ℕ → ℚ := fun t => x t - 2 * dot m x d / dot m d d * d t

/-- A reflection keeps inner products. -/
theorem dot_refl (m : ℕ) (d x y : ℕ → ℚ) (hd : dot m d d ≠ 0) :
    dot m (refl m d x) (refl m d y) = dot m x y := by
  have e : ∀ t, refl m d x t * refl m d y t =
      x t * y t - 2 * dot m y d / dot m d d * (x t * d t) - 2 * dot m x d / dot m d d * (y t * d t)
        + 2 * dot m x d / dot m d d * (2 * dot m y d / dot m d d) * (d t * d t) := by
    intro t; unfold refl; ring
  have e2 : dot m (refl m d x) (refl m d y) =
      dot m x y - 2 * dot m y d / dot m d d * dot m x d - 2 * dot m x d / dot m d d * dot m y d
        + 2 * dot m x d / dot m d d * (2 * dot m y d / dot m d d) * dot m d d := by
    show ∑ t ∈ range m, refl m d x t * refl m d y t = _
    rw [sum_congr rfl (fun t _ => e t), sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum]
    rfl
  rw [e2]
  field_simp
  ring

/-! ## Cancellation -/

/-- **Cancellation.**  If `v_0, …, v_(k−1)` in `ℚ^(p+k)` are orthonormal and `a`, `b` are orthogonal to
them, then some `a'`, `b'` in `ℚ^p` have the same inner products as `a`, `b`. -/
theorem cancel2 (k : ℕ) : ∀ (p : ℕ) (v : ℕ → ℕ → ℚ) (a b : ℕ → ℚ),
    (∀ i, i < k → ∀ j, j < k → dot (p + k) (v i) (v j) = if i = j then 1 else 0) →
    (∀ i, i < k → dot (p + k) (v i) a = 0) →
    (∀ i, i < k → dot (p + k) (v i) b = 0) →
    ∃ a' b' : ℕ → ℚ, dot p a' a' = dot (p + k) a a ∧ dot p b' b' = dot (p + k) b b ∧
      dot p a' b' = dot (p + k) a b := by
  induction k with
  | zero => intro p v a b _ _ _; exact ⟨a, b, rfl, rfl, rfl⟩
  | succ k ih =>
    intro p v a b hv ha hb
    obtain ⟨m, hm⟩ : ∃ m, m = p + k := ⟨_, rfl⟩
    have hm1 : p + (k + 1) = m + 1 := by omega
    rw [hm1] at hv ha hb ⊢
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
    have hak : dot (m + 1) u a = 0 := by rw [hu]; exact ha k (Nat.lt_succ_self k)
    have hbk : dot (m + 1) u b = 0 := by rw [hu]; exact hb k (Nat.lt_succ_self k)
    obtain ⟨a', b', ha', hb', hab'⟩ := ih p (fun i => refl (m + 1) d (v i)) (refl (m + 1) d a)
      (refl (m + 1) d b)
      (fun i hi j hj => by
        rw [← hm, hdrop (v i) (v j) (hvk i hi)]
        exact hv i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
      (fun i hi => by
        rw [← hm, hdrop (v i) a (hvk i hi)]
        exact ha i (Nat.lt_succ_of_lt hi))
      (fun i hi => by
        rw [← hm, hdrop (v i) b (hvk i hi)]
        exact hb i (Nat.lt_succ_of_lt hi))
    refine ⟨a', b', ?_, ?_, ?_⟩
    · rw [ha', ← hm, hdrop a a hak]
    · rw [hb', ← hm, hdrop b b hbk]
    · rw [hab', ← hm, hdrop a b hak]

/-- **Cancellation**, for one vector. -/
theorem cancel (k : ℕ) (p : ℕ) (v : ℕ → ℕ → ℚ) (a : ℕ → ℚ)
    (hv : ∀ i, i < k → ∀ j, j < k → dot (p + k) (v i) (v j) = if i = j then 1 else 0)
    (ha : ∀ i, i < k → dot (p + k) (v i) a = 0) :
    ∃ a' : ℕ → ℚ, dot p a' a' = dot (p + k) a a := by
  obtain ⟨a', _, h, _, _⟩ := cancel2 k p v a a hv ha ha
  exact ⟨a', h⟩

/-! ## Blocks of four coordinates -/

theorem sum_blocks (f : ℕ → ℚ) (M : ℕ) :
    ∑ t ∈ range (4 * M), f t
      = ∑ q ∈ range M, (f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : 4 * (M + 1) = 4 * M + 4 := by ring
    rw [e, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun q => f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3))]
    ring

/-- On each block of four coordinates, the matrix of the quaternion `α + βi + γj + δk`. -/
def quat (α β γ δ : ℚ) (y : ℕ → ℚ) : ℕ → ℚ := fun t =>
  if t % 4 = 0 then α * y t - β * y (t + 1) - γ * y (t + 2) - δ * y (t + 3)
  else if t % 4 = 1 then β * y (t - 1) + α * y t - δ * y (t + 1) + γ * y (t + 2)
  else if t % 4 = 2 then γ * y (t - 2) + δ * y (t - 1) + α * y t - β * y (t + 1)
  else δ * y (t - 3) - γ * y (t - 2) + β * y (t - 1) + α * y t

variable (α β γ δ : ℚ) (y : ℕ → ℚ) (q : ℕ)

theorem quat_0 : quat α β γ δ y (4 * q)
    = α * y (4 * q) - β * y (4 * q + 1) - γ * y (4 * q + 2) - δ * y (4 * q + 3) := by
  unfold quat; rw [ite_eq_left (by omega)]

theorem quat_1 : quat α β γ δ y (4 * q + 1)
    = β * y (4 * q) + α * y (4 * q + 1) - δ * y (4 * q + 2) + γ * y (4 * q + 3) := by
  unfold quat; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl

theorem quat_2 : quat α β γ δ y (4 * q + 2)
    = γ * y (4 * q) + δ * y (4 * q + 1) + α * y (4 * q + 2) - β * y (4 * q + 3) := by
  unfold quat; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl

theorem quat_3 : quat α β γ δ y (4 * q + 3)
    = δ * y (4 * q) - γ * y (4 * q + 1) + β * y (4 * q + 2) + α * y (4 * q + 3) := by
  unfold quat; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- `quat` multiplies inner products by `α² + β² + γ² + δ²`. -/
theorem dot_quat (x : ℕ → ℚ) (M : ℕ) :
    dot (4 * M) (quat α β γ δ x) (quat α β γ δ y)
      = (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) * dot (4 * M) x y := by
  unfold dot
  rw [sum_blocks, sum_blocks, mul_sum]
  apply sum_congr rfl
  intro q _
  rw [quat_0, quat_1, quat_2, quat_3, quat_0, quat_1, quat_2, quat_3]
  ring

/-! ## Theorem 1 (a) -/

open OLHDist

/-- **Theorem 1 (a), the rational form.**  If 4 divides `n` and an orthogonal Latin hypercube with `n`
runs and `n − 2` columns exists, then `3(n² − 1) = x² + y²` with rational `x` and `y`. -/
theorem rat_sq_add_sq {M : ℕ} (hM : 1 ≤ M) {rows : List (List ℤ)}
    (h : OLH.IsOLH (4 * M) (4 * M - 2) rows) :
    ∃ x y : ℚ, x * x + y * y = 3 * ((4 * M : ℚ) * (4 * M) - 1) := by
  have horth := olh_orth h
  have hsum := olh_sum h
  have hSpos : (0 : ℤ) < colN (4 * M) := colN_pos (4 * M) (by omega)
  have h3S := three_colN (4 * M)
  obtain ⟨S, hS⟩ : ∃ S : ℚ, S = ((colN (4 * M) : ℤ) : ℚ) := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := by rw [hS]; exact_mod_cast hSpos.ne'
  have hn0 : ((4 * M : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℚ) < ((4 * M : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 4 * M)
    exact this.ne'
  have h3Sq : 3 * S = ((4 * M : ℕ) : ℚ) * (((4 * M : ℕ) : ℚ) ^ 2 - 1) := by
    rw [hS]; exact_mod_cast h3S
  -- Lagrange
  obtain ⟨α, β, γ, δ, hL⟩ := Nat.sum_four_squares (colN (4 * M)).toNat
  have hLq : (α : ℚ) ^ 2 + (β : ℚ) ^ 2 + (γ : ℚ) ^ 2 + (δ : ℚ) ^ 2 = S := by
    have e1 : (((colN (4 * M)).toNat : ℤ)) = colN (4 * M) := Int.toNat_of_nonneg hSpos.le
    have e2 : ((α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 : ℕ) : ℤ) = colN (4 * M) := by rw [hL, e1]
    rw [hS, ← e2]; push_cast; ring
  -- the columns and the all-ones vector
  obtain ⟨xq, hxq⟩ : ∃ xq : ℕ → ℕ → ℚ, xq = fun l i => ((ent rows i l : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨one, hone⟩ : ∃ one : ℕ → ℚ, one = fun _ => 1 := ⟨_, rfl⟩
  have hxx : ∀ l, l < 4 * M - 2 → ∀ l', l' < 4 * M - 2 →
      dot (4 * M) (xq l) (xq l') = if l = l' then S else 0 := by
    intro l hl l' hl'
    have := horth l (mem_range.mpr hl) l' (mem_range.mpr hl')
    have e : dot (4 * M) (xq l) (xq l')
        = ((∑ i ∈ range (4 * M), ent rows i l * ent rows i l' : ℤ) : ℚ) := by
      rw [hxq]; unfold dot; push_cast; rfl
    rw [e, this, hS]
    split_ifs <;> simp
  have hx1 : ∀ l, l < 4 * M - 2 → dot (4 * M) (xq l) one = 0 := by
    intro l hl
    have := hsum l (mem_range.mpr hl)
    have e : dot (4 * M) (xq l) one = ((∑ i ∈ range (4 * M), ent rows i l : ℤ) : ℚ) := by
      rw [hxq, hone]; unfold dot; push_cast; exact sum_congr rfl (fun i _ => mul_one _)
    rw [e, this]; simp
  have h11 : dot (4 * M) one one = ((4 * M : ℕ) : ℚ) := by
    rw [hone]; unfold dot; simp
  -- the orthonormal vectors and the vector `a`
  have e2 : 2 + (4 * M - 2) = 4 * M := by omega
  obtain ⟨a', ha'⟩ := cancel (4 * M - 2) 2
    (fun l t => S⁻¹ * quat α β γ δ (xq l) t)
    (fun t => (3 / ((4 * M : ℕ) : ℚ)) * quat α β γ δ one t)
    (fun l hl l' hl' => by
      rw [e2, dot_smul, dot_quat, hLq, hxx l hl l' hl']
      split_ifs
      · field_simp
      · simp)
    (fun l hl => by
      rw [e2, dot_smul, dot_quat, hLq, hx1 l hl]; simp)
  rw [e2, dot_smul, dot_quat, hLq, h11] at ha'
  refine ⟨a' 0, a' 1, ?_⟩
  have e3 : dot 2 a' a' = a' 0 * a' 0 + a' 1 * a' 1 := by
    unfold dot; rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  rw [← e3, ha']
  push_cast at h3Sq hn0 ⊢
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hn0 hn0)]
  linear_combination (3 * (4 * (M : ℚ))) * h3Sq

/-- **Theorem 1 (a), the equation.**  If 4 divides `n` and an orthogonal Latin hypercube with `n` runs
and `n − 2` columns exists, then `x² + y² = 3(n² − 1)z²` has an integer solution with `z ≠ 0`. -/
theorem law_of_four_dvd {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) {rows : List (List ℤ)}
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = 3 * ((n : ℤ) * n - 1) * (z * z) := by
  obtain ⟨M, rfl⟩ : ∃ M, n = 4 * M := ⟨n / 4, by omega⟩
  obtain ⟨p, q, hpq⟩ := rat_sq_add_sq (by omega) h
  refine ⟨p.num * q.den, q.num * p.den, p.den * q.den, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast p.den_ne_zero) (by exact_mod_cast q.den_ne_zero)
  · have e1 := Rat.mul_den_eq_num p
    have e2 := Rat.mul_den_eq_num q
    have hQ : ((p.num * (q.den : ℤ) * (p.num * (q.den : ℤ)) + q.num * (p.den : ℤ) * (q.num * (p.den : ℤ)) : ℤ) : ℚ)
        = ((3 * (((4 * M : ℕ) : ℤ) * ((4 * M : ℕ) : ℤ) - 1) * ((p.den : ℤ) * (q.den : ℤ) * ((p.den : ℤ) * (q.den : ℤ))) : ℤ) : ℚ) := by
      push_cast
      rw [← e1, ← e2]
      linear_combination ((p.den : ℚ) * (q.den : ℚ)) ^ 2 * hpq
    exact_mod_cast hQ

end OLHCancel
