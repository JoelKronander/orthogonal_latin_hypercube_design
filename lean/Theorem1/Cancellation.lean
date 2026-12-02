import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import OLH.Entries

/-!
# Tools for the reduction of Section 3

* `dot m x y`: the inner product of the first `m` coordinates of two rational vectors;
* `refl`, `dot_refl`: the reflection in the hyperplane orthogonal to `d` keeps all inner products;
* `quat`, `dot_quat`: for `S = α² + β² + γ² + δ²`, the map that acts on each block of four coordinates
  by the matrix of the quaternion `α + βi + γj + δk` multiplies every inner product by `S`.

The cancellation step (`cancelF`) and the reduction lemma are in `Theorem1/Reduction.lean`.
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

end OLHCancel
