import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import OLH_h4

/-!
# Doubly regular tournaments and the lift from `v²` runs to `4 v²` runs

`OLH_h4.lean` proves the lift: an orthogonal Latin hypercube with `m` runs and `k` columns and
a matrix `C` with `3 m` rows and `k` orthogonal columns, whose blocks of three rows are signed
permutations of `(2, 1, 0)` (`IsH4Coeff m k C`), give an orthogonal Latin hypercube with `4 m`
runs and `k` columns.  This file builds such a matrix with `m = v²` and `k = v` from a doubly
regular tournament of order `v ≥ 10` (`psi_sq`).

* `IsDRT v S`: `S` is the matrix of a doubly regular tournament on `0, …, v - 1`, with
  `S x j = 1` for an arc from `x` to `j`, `-1` for an arc from `j` to `x`, and `0` on the
  diagonal: `S` is skew, its columns sum to zero, and two different columns have inner
  product `-1`.
* `blk S a b d x j`: the block of three entries in block row `x`, column `j`: `d` on the
  diagonal, `a` on an arc from `x` to `j`, `b` otherwise.
* `layer_dot`: two different columns of the `3v × v` matrix of these blocks have inner product
  `(v P·P + 2 P·R - Q·Q)/4`, where `P = a + b`, `Q = a - b`, `R = 2d - a - b`.
* The stack (`stackC`): 5 layers with `a = (2,1,0)`, `b = (-2,0,1)`, `d = (1,2,0)`, 5 layers
  with the same `a`, `b` and `d = (2,-1,0)`, and `v - 10` layers with `a = d = (2,1,0)`,
  `b = -a`.  The inner products per layer are `(2v - 14)/4`, `(2v - 26)/4` and `-5`, and
  `5 (2v - 14) + 5 (2v - 26) - 20 (v - 10) = 0`.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHTour

open Finset OLH

theorem sumTo_eq (n : ℕ) (f : ℕ → ℤ) : sumTo n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl

/-- The matrix of a doubly regular tournament of order `v`. -/
structure IsDRT (v : ℕ) (S : ℕ → ℕ → ℤ) : Prop where
  diag : ∀ x, x < v → S x x = 0
  pm : ∀ x j, x < v → j < v → x ≠ j → S x j = 1 ∨ S x j = -1
  skew : ∀ x j, x < v → j < v → S j x = -S x j
  colsum : ∀ j, j < v → ∑ x ∈ range v, S x j = 0
  colprod : ∀ i j, i < v → j < v → i ≠ j → ∑ x ∈ range v, S x i * S x j = -1

theorem sum_mul_delta (v j : ℕ) (hj : j < v) (f : ℕ → ℤ) :
    ∑ x ∈ range v, f x * (if x = j then (1 : ℤ) else 0) = f j := by
  have e : ∀ x ∈ range v, f x * (if x = j then (1 : ℤ) else 0) = if x = j then f x else 0 := by
    intro x _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  simp [hj]

/-- The inner product of two columns `P + S Q + δ R`, coordinate by coordinate. -/
theorem block_dot {v : ℕ} {S : ℕ → ℕ → ℤ} (h : IsDRT v S) {i j : ℕ} (hi : i < v) (hj : j < v)
    (hij : i ≠ j) (P Q R : ℤ) :
    ∑ x ∈ range v, (P + S x i * Q + (if x = i then (1 : ℤ) else 0) * R) *
        (P + S x j * Q + (if x = j then (1 : ℤ) else 0) * R) =
      v * P ^ 2 + 2 * P * R - Q ^ 2 := by
  have s0 : ∑ _x ∈ range v, (1 : ℤ) = v := by simp
  have s1 : ∑ x ∈ range v, S x j = 0 := h.colsum j hj
  have s2 : ∑ x ∈ range v, S x i = 0 := h.colsum i hi
  have s3 : ∑ x ∈ range v, S x i * S x j = -1 := h.colprod i j hi hj hij
  have s4 : ∑ x ∈ range v, S x i * (if x = j then (1 : ℤ) else 0) = S j i :=
    sum_mul_delta v j hj (fun x => S x i)
  have s5 : ∑ x ∈ range v, S x j * (if x = i then (1 : ℤ) else 0) = S i j :=
    sum_mul_delta v i hi (fun x => S x j)
  have s6 : ∑ x ∈ range v, (if x = i then (1 : ℤ) else 0) * (if x = j then (1 : ℤ) else 0) = 0 := by
    rw [sum_mul_delta v j hj (fun x => if x = i then (1 : ℤ) else 0)]
    simp [Ne.symm hij]
  have s7 : ∑ x ∈ range v, (1 : ℤ) * (if x = j then (1 : ℤ) else 0) = 1 :=
    sum_mul_delta v j hj (fun _ => 1)
  have s8 : ∑ x ∈ range v, (1 : ℤ) * (if x = i then (1 : ℤ) else 0) = 1 :=
    sum_mul_delta v i hi (fun _ => 1)
  have expand : ∑ x ∈ range v, (P + S x i * Q + (if x = i then (1 : ℤ) else 0) * R) *
        (P + S x j * Q + (if x = j then (1 : ℤ) else 0) * R) =
      P ^ 2 * ∑ _x ∈ range v, (1 : ℤ) + P * Q * ∑ x ∈ range v, S x j
        + P * R * ∑ x ∈ range v, (1 : ℤ) * (if x = j then (1 : ℤ) else 0)
        + Q * P * ∑ x ∈ range v, S x i + Q ^ 2 * ∑ x ∈ range v, S x i * S x j
        + Q * R * ∑ x ∈ range v, S x i * (if x = j then (1 : ℤ) else 0)
        + R * P * ∑ x ∈ range v, (1 : ℤ) * (if x = i then (1 : ℤ) else 0)
        + R * Q * ∑ x ∈ range v, S x j * (if x = i then (1 : ℤ) else 0)
        + R ^ 2 * ∑ x ∈ range v, (if x = i then (1 : ℤ) else 0) * (if x = j then (1 : ℤ) else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [expand, s0, s1, s2, s3, s4, s5, s6, s7, s8, h.skew i j hi hj]
  ring

/-! ## Blocks -/

/-- The vector `(a0, a1, a2)` as a function of the place `0, 1, 2`. -/
def vec (a0 a1 a2 : ℤ) : ℕ → ℤ := fun p => if p = 0 then a0 else if p = 1 then a1 else a2

/-- The block in block row `x` and column `j`: `d` on the diagonal, `a` on an arc from `x`
to `j`, `b` otherwise. -/
def blk (S : ℕ → ℕ → ℤ) (a b d : ℕ → ℤ) (x j : ℕ) : ℕ → ℤ :=
  fun p => if x = j then d p else if S x j = 1 then a p else b p

/-- Inner product of two blocks. -/
def dot3 (f g : ℕ → ℤ) : ℤ := f 0 * g 0 + f 1 * g 1 + f 2 * g 2

theorem two_blk {v : ℕ} {S : ℕ → ℕ → ℤ} (h : IsDRT v S) {x j : ℕ} (hx : x < v) (hj : j < v)
    (a b d : ℕ → ℤ) (p : ℕ) :
    2 * blk S a b d x j p =
      (a p + b p) + S x j * (a p - b p) + (if x = j then (1 : ℤ) else 0) * (2 * d p - a p - b p) := by
  unfold blk
  by_cases hxj : x = j
  · subst hxj
    rw [h.diag x hx]
    simp
  · rcases h.pm x j hx hj hxj with e | e
    · rw [e]
      simp [hxj]
      ring
    · rw [e]
      simp [hxj]
      ring

/-- Two different columns of the matrix of blocks: four times their inner product. -/
theorem layer_dot {v : ℕ} {S : ℕ → ℕ → ℤ} (h : IsDRT v S) {i j : ℕ} (hi : i < v) (hj : j < v)
    (hij : i ≠ j) (a b d : ℕ → ℤ) :
    4 * ∑ x ∈ range v, dot3 (blk S a b d x i) (blk S a b d x j) =
      (v * (a 0 + b 0) ^ 2 + 2 * (a 0 + b 0) * (2 * d 0 - a 0 - b 0) - (a 0 - b 0) ^ 2)
      + (v * (a 1 + b 1) ^ 2 + 2 * (a 1 + b 1) * (2 * d 1 - a 1 - b 1) - (a 1 - b 1) ^ 2)
      + (v * (a 2 + b 2) ^ 2 + 2 * (a 2 + b 2) * (2 * d 2 - a 2 - b 2) - (a 2 - b 2) ^ 2) := by
  have hp : ∀ p : ℕ, 4 * ∑ x ∈ range v, blk S a b d x i p * blk S a b d x j p =
      v * (a p + b p) ^ 2 + 2 * (a p + b p) * (2 * d p - a p - b p) - (a p - b p) ^ 2 := by
    intro p
    rw [← block_dot h hi hj hij (a p + b p) (a p - b p) (2 * d p - a p - b p), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← two_blk h (mem_range.mp hx) hi, ← two_blk h (mem_range.mp hx) hj]
    ring
  unfold dot3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add, hp 0, hp 1, hp 2]

/-! ## The stack of `v` layers -/

def vA : ℕ → ℤ := vec 2 1 0
def vB : ℕ → ℤ := vec (-2) 0 1
def vNA : ℕ → ℤ := vec (-2) (-1) 0
def dP : ℕ → ℤ := vec 1 2 0
def dM : ℕ → ℤ := vec 2 (-1) 0

/-- The block in block row `i = c v + x` (layer `c`, row `x`) and column `j`. -/
def stackEntry (v : ℕ) (S : ℕ → ℕ → ℤ) (i j : ℕ) : ℕ → ℤ :=
  if i / v < 5 then blk S vA vB dP (i % v) j
  else if i / v < 10 then blk S vA vB dM (i % v) j
  else blk S vA vNA vA (i % v) j

/-- The matrix with `3 v²` rows and `v` columns. -/
def stackC (v : ℕ) (S : ℕ → ℕ → ℤ) : List (List ℤ) :=
  mkRows (3 * (v * v)) v (fun r j => stackEntry v S (r / 3) j (r % 3))

theorem cEntry_stack {v : ℕ} (S : ℕ → ℕ → ℤ) {i j p : ℕ} (hi : i < v * v) (hj : j < v)
    (hp : p < 3) : cEntry (stackC v S) i j p = stackEntry v S i j p := by
  have hr : 3 * i + p < 3 * (v * v) := by omega
  have e1 : (3 * i + p) / 3 = i := by omega
  have e2 : (3 * i + p) % 3 = p := by omega
  unfold cEntry stackC mkRows
  simp [List.getD_eq_getElem?_getD, hr, hj, e1, e2]

theorem stack_isSP (v : ℕ) (S : ℕ → ℕ → ℤ) (i j : ℕ) :
    isSP (stackEntry v S i j 0) (stackEntry v S i j 1) (stackEntry v S i j 2) = true := by
  unfold stackEntry blk
  split_ifs <;> decide

theorem stack_layer {v : ℕ} (S : ℕ → ℕ → ℤ) {c x : ℕ} (hx : x < v) (j : ℕ) :
    stackEntry v S (c * v + x) j =
      if c < 5 then blk S vA vB dP x j
      else if c < 10 then blk S vA vB dM x j
      else blk S vA vNA vA x j := by
  unfold stackEntry
  rw [digit_div hx, digit_mod hx]

theorem stack_orth {v : ℕ} {S : ℕ → ℕ → ℤ} (h : IsDRT v S) (hv : 10 ≤ v) {j₁ j₂ : ℕ}
    (h₁ : j₁ < v) (h₂ : j₂ < v) (hne : j₁ ≠ j₂) :
    sumTo (v * v) (fun i => dot3 (stackEntry v S i j₁) (stackEntry v S i j₂)) = 0 := by
  rw [sumTo_mul]
  simp only [sumTo_eq]
  have hc : ∀ c ∈ range v,
      4 * ∑ x ∈ range v, dot3 (stackEntry v S (c * v + x) j₁) (stackEntry v S (c * v + x) j₂) =
        if c < 5 then 2 * (v : ℤ) - 14 else if c < 10 then 2 * (v : ℤ) - 26 else -20 := by
    intro c _
    by_cases c5 : c < 5
    · have e : ∑ x ∈ range v,
          dot3 (stackEntry v S (c * v + x) j₁) (stackEntry v S (c * v + x) j₂) =
          ∑ x ∈ range v, dot3 (blk S vA vB dP x j₁) (blk S vA vB dP x j₂) :=
        Finset.sum_congr rfl (fun x hx => by
          rw [stack_layer S (mem_range.mp hx), stack_layer S (mem_range.mp hx)]
          simp only [c5, ↓reduceIte])
      rw [e, layer_dot h h₁ h₂ hne]
      simp only [c5, ↓reduceIte]
      simp [vA, vB, dP, vec]
      ring
    · by_cases c10 : c < 10
      · have e : ∑ x ∈ range v,
            dot3 (stackEntry v S (c * v + x) j₁) (stackEntry v S (c * v + x) j₂) =
            ∑ x ∈ range v, dot3 (blk S vA vB dM x j₁) (blk S vA vB dM x j₂) :=
          Finset.sum_congr rfl (fun x hx => by
            rw [stack_layer S (mem_range.mp hx), stack_layer S (mem_range.mp hx)]
            simp only [c5, c10, ↓reduceIte])
        rw [e, layer_dot h h₁ h₂ hne]
        simp only [c5, c10, ↓reduceIte]
        simp [vA, vB, dM, vec]
        ring
      · have e : ∑ x ∈ range v,
            dot3 (stackEntry v S (c * v + x) j₁) (stackEntry v S (c * v + x) j₂) =
            ∑ x ∈ range v, dot3 (blk S vA vNA vA x j₁) (blk S vA vNA vA x j₂) :=
          Finset.sum_congr rfl (fun x hx => by
            rw [stack_layer S (mem_range.mp hx), stack_layer S (mem_range.mp hx)]
            simp only [c5, c10, ↓reduceIte])
        rw [e, layer_dot h h₁ h₂ hne]
        simp only [c5, c10, ↓reduceIte]
        simp [vA, vNA, vec]
  have htot : ∑ c ∈ range v,
      (if c < 5 then 2 * (v : ℤ) - 14 else if c < 10 then 2 * (v : ℤ) - 26 else -20) = 0 := by
    obtain ⟨w, rfl⟩ : ∃ w, v = 10 + w := ⟨v - 10, by omega⟩
    rw [Finset.sum_range_add]
    have e2 : ∀ c ∈ range w,
        (if 10 + c < 5 then 2 * ((10 + w : ℕ) : ℤ) - 14
          else if 10 + c < 10 then 2 * ((10 + w : ℕ) : ℤ) - 26 else -20) = -20 := by
      intro c _
      split_ifs <;> omega
    rw [Finset.sum_congr rfl e2]
    simp [Finset.sum_range_succ]
    ring
  have h4 : 4 * ∑ c ∈ range v, ∑ x ∈ range v,
      dot3 (stackEntry v S (c * v + x) j₁) (stackEntry v S (c * v + x) j₂) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hc, htot]
  omega

/-- **ψ(v²) ≥ v.**  A doubly regular tournament of order `v ≥ 10` gives a matrix with `3 v²`
rows and `v` orthogonal columns whose blocks are signed permutations of `(2, 1, 0)`. -/
theorem psi_sq {v : ℕ} {S : ℕ → ℕ → ℤ} (h : IsDRT v S) (hv : 10 ≤ v) :
    IsH4Coeff (v * v) v (stackC v S) := by
  refine ⟨?_, ?_⟩
  · intro i hi j hj
    rw [cEntry_stack S hi hj (by omega), cEntry_stack S hi hj (by omega),
      cEntry_stack S hi hj (by omega)]
    exact stack_isSP v S i j
  · intro j₁ h₁ j₂ h₂ hne
    rw [← stack_orth h hv h₁ h₂ hne]
    apply sumTo_congr
    intro i hi
    rw [cEntry_stack S hi h₁ (by omega), cEntry_stack S hi h₁ (by omega),
      cEntry_stack S hi h₁ (by omega), cEntry_stack S hi h₂ (by omega),
      cEntry_stack S hi h₂ (by omega), cEntry_stack S hi h₂ (by omega)]
    rfl

/-- With the lift: a doubly regular tournament of order `v ≥ 10` and an orthogonal Latin
hypercube with `v²` runs and `v` columns give one with `4 v²` runs and `v` columns. -/
theorem exists_olh_four_sq {v : ℕ} {S : ℕ → ℕ → ℤ} (h : IsDRT v S) (hv : 10 ≤ v)
    (hL : ∃ L : List (List ℤ), IsOLH (v * v) v L) :
    ∃ D : List (List ℤ), IsOLH (4 * (v * v)) v D :=
  exists_h4lift hL ⟨_, psi_sq h hv⟩

end OLHTour
