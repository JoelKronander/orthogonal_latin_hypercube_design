import Theorem4.Converse

/-!
# Second-order terms: the sums of the products of three columns

For columns `a`, `b`, `c` of a design let `T3 a b c = Σ_i x_ia x_ib x_ic`, the inner product of column `a`
with the entrywise product of the columns `b` and `c`.  It is zero when the linear effect of `a` is
orthogonal to the second-order effect of `b` and `c`.

* `T3_sq_sum`: the sum of `T3 a b c ^ 2` over all ordered triples of columns is the sum of the cubes of
  the inner products of the runs.
* `cube_sum_sq`: an identity that writes `2 n² Σ_ij (x_i · x_j)³` as `2 n k (2k − n) N³` plus terms that
  are not negative.
* `cube_bound`: so `k (2k − n) N³ ≤ n Σ_ij (x_i · x_j)³`.
* `cube_eq_iff`: equality holds exactly when no two runs are closer than the bound of Theorem 4.

As in `Theorem4/Bound.lean`, the first sections are about an integer array `x i l` whose columns are
mutually orthogonal with squared length `N`; the last section is about a design.
-/

open Finset

namespace OLHDist

section sums

variable (n k : ℕ) (x : ℕ → ℕ → ℤ)

/-- The sum over the rows of the products of the entries in the columns `a`, `b` and `c`. -/
def T3 (a b c : ℕ) : ℤ := ∑ i ∈ range n, x i a * x i b * x i c

theorem cube_expand (u : ℕ → ℤ) :
    (∑ a ∈ range k, u a) ^ 3 = ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, u a * (u b * u c) := by
  rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- A sum over the rows moves in front of three sums over the columns. -/
theorem sum_comm3 (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, ∑ i ∈ range n, f a b c i
      = ∑ i ∈ range n, ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, f a b c i := by
  calc ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, ∑ i ∈ range n, f a b c i
      = ∑ a ∈ range k, ∑ b ∈ range k, ∑ i ∈ range n, ∑ c ∈ range k, f a b c i :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a ∈ range k, ∑ i ∈ range n, ∑ b ∈ range k, ∑ c ∈ range k, f a b c i :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i ∈ range n, ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, f a b c i := Finset.sum_comm

/-- The sum of the squares of the three-column sums is the sum of the cubes of the inner products of
the rows. -/
theorem T3_sq_sum :
    ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, (T3 n x a b c) ^ 2
      = ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3 := by
  have h1 : ∀ a b c, (T3 n x a b c) ^ 2
      = ∑ i ∈ range n, ∑ j ∈ range n, (x i a * x j a) * ((x i b * x j b) * (x i c * x j c)) := by
    intro a b c
    unfold T3
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ i j, (B k x i j) ^ 3
      = ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k,
          (x i a * x j a) * ((x i b * x j b) * (x i c * x j c)) := by
    intro i j
    unfold B
    exact cube_expand k (fun a => x i a * x j a)
  calc ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, (T3 n x a b c) ^ 2
      = ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, ∑ i ∈ range n,
          ∑ j ∈ range n, (x i a * x j a) * ((x i b * x j b) * (x i c * x j c)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => h1 a b c
    _ = ∑ i ∈ range n, ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k,
          ∑ j ∈ range n, (x i a * x j a) * ((x i b * x j b) * (x i c * x j c)) :=
        sum_comm3 n k (fun a b c i => ∑ j ∈ range n, (x i a * x j a) * ((x i b * x j b) * (x i c * x j c)))
    _ = ∑ i ∈ range n, ∑ j ∈ range n, ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k,
          (x i a * x j a) * ((x i b * x j b) * (x i c * x j c)) :=
        Finset.sum_congr rfl fun i _ =>
          sum_comm3 n k (fun a b c j => (x i a * x j a) * ((x i b * x j b) * (x i c * x j c)))
    _ = ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (h2 i j).symm

end sums

section abstract

variable (n k : ℕ) (x : ℕ → ℕ → ℤ) (N : ℤ)

/-- `(x_i · x_j)² (2N − |x_i − x_j|²)` for two different rows, and 0 for a row and itself.  It is not
negative, and it is zero exactly when the two rows are orthogonal or at squared distance `2N`. -/
def Dterm (i j : ℕ) : ℤ := if i = j then 0 else (B k x i j) ^ 2 * (2 * N - E k x i j)

variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range n, x i l * x i l' = if l = l' then N else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range n, x i l = 0)

include horth in
theorem B_sq_row (i : ℕ) : ∑ j ∈ range n, (B k x i j) ^ 2 = N * B k x i i := by
  rw [← B_mul n k x N horth i i]
  exact Finset.sum_congr rfl fun j _ => by rw [B_comm k x i j]; ring

include horth in
theorem B_sq_col (j : ℕ) : ∑ i ∈ range n, (B k x i j) ^ 2 = N * B k x j j := by
  rw [← B_mul n k x N horth j j]
  exact Finset.sum_congr rfl fun i _ => by ring

include horth in
/-- The cubes of the inner products of the rows, the terms `Dterm` and the squared lengths of the rows. -/
theorem cube_sum :
    ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j
      = 2 * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3 + 2 * k * N ^ 3
        - 4 * N * ∑ i ∈ range n, (B k x i i) ^ 2 := by
  have ht := B_trace n k x N horth
  have inner : ∀ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j
      = (2 * N - B k x i i) * (N * B k x i i) - ∑ j ∈ range n, B k x j j * (B k x i j) ^ 2
        + 2 * ∑ j ∈ range n, (B k x i j) ^ 3 - 2 * N * (B k x i i) ^ 2 := by
    intro i hi
    have e : ∀ j ∈ range n, Dterm k x N i j
        = ((2 * N - B k x i i) * (B k x i j) ^ 2 - B k x j j * (B k x i j) ^ 2 + 2 * (B k x i j) ^ 3)
          - (if i = j then (1 : ℤ) else 0) * (2 * N * (B k x j j) ^ 2) := by
      intro j _
      unfold Dterm
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        ring
      · simp only [hij, ↓reduceIte]
        rw [E_eq]
        ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, B_sq_row n k x N horth i,
      sum_delta_left n i hi (fun j => 2 * N * (B k x j j) ^ 2)]
  have cross : ∑ i ∈ range n, ∑ j ∈ range n, B k x j j * (B k x i j) ^ 2
      = N * ∑ j ∈ range n, (B k x j j) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, B_sq_col n k x N horth j]
    ring
  have diag : ∑ i ∈ range n, (2 * N - B k x i i) * (N * B k x i i)
      = 2 * N * N * (k * N) - N * ∑ i ∈ range n, (B k x i i) ^ 2 := by
    have e : ∀ i ∈ range n, (2 * N - B k x i i) * (N * B k x i i)
        = 2 * N * N * B k x i i - N * (B k x i i) ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ht]
  rw [Finset.sum_congr rfl inner, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, cross, diag, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

include horth in
/-- The identity behind the bound: `2 n² Σ_ij (x_i · x_j)³` is `2 n k (2k − n) N³` plus two terms that
are not negative. -/
theorem cube_sum_sq :
    2 * (n : ℤ) ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3
      = 2 * n * (k * (2 * k - n) * N ^ 3)
        + (n : ℤ) ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j
        + 4 * N * ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 := by
  have ht := B_trace n k x N horth
  have hc := cube_sum n k x N horth
  have h2 : ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 =
      n * n * ∑ i ∈ range n, (B k x i i) ^ 2 - 2 * n * (k * N) * ∑ i ∈ range n, B k x i i
        + n * (k * N) ^ 2 := by
    have e : ∀ i ∈ range n, (n * B k x i i - k * N) ^ 2 =
        n * n * (B k x i i) ^ 2 - 2 * n * (k * N) * B k x i i + (k * N) ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  rw [hc, h2, ht]
  ring

include horth in
theorem Dterm_nonneg (hN : 0 < N) (i j : ℕ) (hi : i ∈ range n) (hj : j ∈ range n) :
    0 ≤ Dterm k x N i j := by
  unfold Dterm
  split_ifs with hij
  · exact le_refl 0
  · exact mul_nonneg (sq_nonneg _) (by linarith [E_le n k x N horth hN i j hi hj hij])

include horth in
/-- **The bound.**  `k (2k − n) N³ ≤ n Σ_ij (x_i · x_j)³`. -/
theorem cube_bound (hN : 0 < N) (hn : 0 < n) :
    k * (2 * k - n) * N ^ 3 ≤ n * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3 := by
  have hid := cube_sum_sq n k x N horth
  have hD : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => Dterm_nonneg n k x N horth hN i j hi hj
  have hS : 0 ≤ ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : 0 ≤ (n : ℤ) ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j :=
    mul_nonneg (sq_nonneg _) hD
  have h2 : 0 ≤ 4 * N * ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 :=
    mul_nonneg (by linarith) hS
  have h3 : 2 * (n : ℤ) * (k * (2 * k - n) * N ^ 3)
      ≤ 2 * n * (n * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3) := by
    have e : 2 * (n : ℤ) * (n * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3)
        = 2 * (n : ℤ) ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3 := by ring
    rw [e, hid]
    linarith
  exact le_of_mul_le_mul_left h3 (by linarith)

include horth hsum in
/-- **Equality.**  The bound is an equality exactly when no two rows are closer than `2kN/n`. -/
theorem cube_eq_iff (hN : 0 < N) (hn : 0 < n) (hk : k ≤ n) :
    n * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3 = k * (2 * k - n) * N ^ 3 ↔
      ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → 2 * k * N ≤ n * E k x i j := by
  have hid := cube_sum_sq n k x N horth
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hkn : (k : ℤ) ≤ n := by exact_mod_cast hk
  have hDnn : ∀ i ∈ range n, ∀ j ∈ range n, 0 ≤ Dterm k x N i j :=
    fun i hi j hj => Dterm_nonneg n k x N horth hN i j hi hj
  have hD : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => hDnn i hi j hj
  have hS : 0 ≤ ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : 2 * (n : ℤ) * (n * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3)
      = 2 * (n : ℤ) ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3 := by ring
  constructor
  · intro heq
    -- both terms that are not negative vanish
    have hz : (n : ℤ) ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j
        + 4 * N * ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 = 0 := by
      have := hid
      rw [← e, heq] at this
      linarith
    have h1 : 0 ≤ (n : ℤ) ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j :=
      mul_nonneg (sq_nonneg _) hD
    have h2 : 0 ≤ 4 * N * ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 :=
      mul_nonneg (by linarith) hS
    have hD0 : ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j = 0 := by
      have : (n : ℤ) ^ 2 * ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j = 0 := by linarith
      rcases mul_eq_zero.mp this with z | z
      · exact absurd z (by positivity)
      · exact z
    have hS0 : ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 = 0 := by
      have : 4 * N * ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with z | z
      · exact absurd z (by linarith)
      · exact z
    have hd : ∀ i ∈ range n, n * B k x i i = k * N := by
      intro i hi
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hS0 i hi
      have h2 : n * B k x i i - k * N = 0 := by
        rcases mul_eq_zero.mp (by rw [← pow_two]; exact h1 :
          (n * B k x i i - k * N) * (n * B k x i i - k * N) = 0) with h | h <;> exact h
      linarith
    intro i hi j hj hij
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => Finset.sum_nonneg fun j hj => hDnn i hi j hj)).mp hD0 i hi
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hDnn i hi j hj)).mp h1 j hj
    unfold Dterm at h2
    simp only [hij, ↓reduceIte] at h2
    have he : n * E k x i j = n * B k x i i + n * B k x j j - 2 * (n * B k x i j) := by
      rw [E_eq]
      ring
    rcases mul_eq_zero.mp h2 with h | h
    · have hb : B k x i j = 0 := by
        rcases mul_eq_zero.mp (by rw [← pow_two]; exact h : B k x i j * B k x i j = 0) with z | z <;>
          exact z
      rw [he, hd i hi, hd j hj, hb]
      linarith
    · have h2N : E k x i j = 2 * N := by linarith
      rw [h2N]
      nlinarith
  · intro hfar
    obtain ⟨hd, hdi⟩ := far_consequences n k x N horth hsum hN hfar
    have hD0 : ∑ i ∈ range n, ∑ j ∈ range n, Dterm k x N i j = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      unfold Dterm
      split_ifs with hij
      · rfl
      · rcases hdi i hi j hj hij with h | h
        · have he : n * E k x i j = n * B k x i i + n * B k x j j - 2 * (n * B k x i j) := by
            rw [E_eq]
            ring
          rw [hd i hi, hd j hj] at he
          have hb : (n : ℤ) * B k x i j = 0 := by linarith
          have hb0 : B k x i j = 0 := by
            rcases mul_eq_zero.mp hb with z | z
            · exact absurd z (by linarith)
            · exact z
          rw [hb0]
          ring
        · rw [h]
          ring
    have hS0 : ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hd i hi]
      ring
    rw [hD0, hS0] at hid
    have h3 : 2 * (n : ℤ) * (n * ∑ i ∈ range n, ∑ j ∈ range n, (B k x i j) ^ 3)
        = 2 * n * (k * (2 * k - n) * N ^ 3) := by
      rw [e, hid]
      ring
    exact mul_left_cancel₀ (by linarith : (2 * (n : ℤ)) ≠ 0) h3

end abstract

/-! ## For a design -/

section design

variable {n k : ℕ} {rows : List (List ℤ)} (h : OLH.IsOLH n k rows)

include h in
/-- **Second-order terms, the bound.**  For an orthogonal Latin hypercube with `n` runs and `k` columns, the
sum of the squares of the three-column sums is at least `k (2k − n) S³ / n`. -/
theorem three_columns_bound (hn2 : 2 ≤ n) :
    (k : ℤ) * (2 * k - n) * (colN n) ^ 3
      ≤ n * ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, (T3 n (ent rows) a b c) ^ 2 := by
  rw [T3_sq_sum]
  exact cube_bound n k (ent rows) (colN n) (olh_orth h) (colN_pos n hn2) (by omega)

include h in
/-- **Second-order terms, equality.**  The bound is an equality exactly when no two runs are at squared
distance less than `2kS/n`, the bound of Theorem 4. -/
theorem three_columns_eq_iff (hn2 : 2 ≤ n) (hk : k ≤ n) :
    n * ∑ a ∈ range k, ∑ b ∈ range k, ∑ c ∈ range k, (T3 n (ent rows) a b c) ^ 2
        = (k : ℤ) * (2 * k - n) * (colN n) ^ 3 ↔
      ∀ i j, i < n → j < n → i ≠ j →
        2 * k * ((n : ℤ) ^ 2 - 1) ≤ 3 * OLH.sqdist (rows.getD i []) (rows.getD j []) := by
  rw [T3_sq_sum, cube_eq_iff n k (ent rows) (colN n) (olh_orth h) (olh_sum h) (colN_pos n hn2)
    (by omega) hk]
  have h3 := three_colN n
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  constructor
  · intro hfar i j hi hj hij
    have h1 := hfar i (mem_range.mpr hi) j (mem_range.mpr hj) hij
    rw [olh_sqdist h i j hi hj]
    have h2 : (n : ℤ) * (2 * k * ((n : ℤ) ^ 2 - 1)) ≤ n * (3 * E k (ent rows) i j) := by
      have e : (n : ℤ) * (2 * k * ((n : ℤ) ^ 2 - 1)) = 3 * (2 * k * colN n) := by
        rw [show (3 : ℤ) * (2 * k * colN n) = 2 * k * (3 * colN n) by ring, h3]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left h2 hn0
  · intro hfar
    exact far_of_design h (by omega) hfar

end design

end OLHDist
