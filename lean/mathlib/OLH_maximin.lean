import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import OLH_dist
import OLH_groups

/-!
# The smallest distance between two runs of an orthogonal Latin hypercube

Integer scaling; `S = n(n² - 1)/3` is the squared length of a column.

* `maximin_bound`: in an orthogonal Latin hypercube with `n` runs and `k ≤ n - 2` columns, two runs are
  at squared distance at most `2kS/n`.  The statement is `3 * sqdist ≤ 2 * k * (n² - 1)`.
* `two_distances_olh`: if the runs split into `n - k` classes of equal size and every column sums to
  zero on every class (`OLH.GroupsOK`), then two runs of the same class are at squared distance `2S`
  and two runs of different classes at squared distance `2kS/n`.  So the bound is attained.

The first two sections are about an integer array `x i l` (`i < n`, `l < k`) whose columns are mutually
orthogonal, have the same squared length `N` and sum to zero; the last sections pass from the list
definition `OLH.IsOLH` to such an array.  Uses Mathlib for sums and arithmetic only.
-/

open Finset

namespace OLHDist

section abstract

variable (n k : ℕ) (x : ℕ → ℕ → ℤ) (N : ℤ)

/-- Inner product of the rows `i` and `j`. -/
def B (i j : ℕ) : ℤ := ∑ l ∈ range k, x i l * x j l

/-- Squared distance between the rows `i` and `j`. -/
def E (i j : ℕ) : ℤ := ∑ l ∈ range k, (x i l - x j l) ^ 2

theorem B_comm (i j : ℕ) : B k x i j = B k x j i := by
  unfold B; exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem E_eq (i j : ℕ) : E k x i j = B k x i i + B k x j j - 2 * B k x i j := by
  unfold E B
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem E_self (i : ℕ) : E k x i i = 0 := by
  unfold E; simp

theorem E_nonneg (i j : ℕ) : 0 ≤ E k x i j := by
  unfold E; exact Finset.sum_nonneg fun l _ => sq_nonneg _

variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range n, x i l * x i l' = if l = l' then N else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range n, x i l = 0)

include horth in
/-- The matrix of inner products of the rows is `N` times a projection. -/
theorem B_mul (i j : ℕ) : ∑ r ∈ range n, B k x r i * B k x r j = N * B k x i j := by
  unfold B
  calc ∑ r ∈ range n, (∑ l ∈ range k, x r l * x i l) * (∑ l' ∈ range k, x r l' * x j l')
      = ∑ r ∈ range n, ∑ l ∈ range k, ∑ l' ∈ range k, (x r l * x i l) * (x r l' * x j l') := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul_sum]
    _ = ∑ l ∈ range k, ∑ l' ∈ range k, ∑ r ∈ range n, (x r l * x i l) * (x r l' * x j l') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ l ∈ range k, ∑ l' ∈ range k, (x i l * x j l') * ∑ r ∈ range n, x r l * x r l' := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ l ∈ range k, ∑ l' ∈ range k, (x i l * x j l') * (if l = l' then N else 0) := by
        refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun l' hl' => ?_
        rw [horth l hl l' hl']
    _ = ∑ l ∈ range k, (x i l * x j l) * N := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.sum_eq_single l]
        · simp
        · intro l' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hl h
    _ = N * ∑ l ∈ range k, x i l * x j l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

include hsum in
theorem B_row_sum (i : ℕ) : ∑ j ∈ range n, B k x i j = 0 := by
  unfold B
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [← Finset.mul_sum, hsum l hl, mul_zero]

include horth in
theorem B_trace : ∑ i ∈ range n, B k x i i = k * N := by
  unfold B
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun l hl => (horth l hl l hl)]
  simp

include horth in
theorem B_diff_sq (i j : ℕ) :
    ∑ r ∈ range n, (B k x r i - B k x r j) ^ 2 = N * E k x i j := by
  have h1 := B_mul n k x N horth i i
  have h2 := B_mul n k x N horth j j
  have h3 := B_mul n k x N horth i j
  rw [E_eq]
  calc ∑ r ∈ range n, (B k x r i - B k x r j) ^ 2
      = ∑ r ∈ range n, (B k x r i * B k x r i + B k x r j * B k x r j - 2 * (B k x r i * B k x r j)) := by
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = N * B k x i i + N * B k x j j - 2 * (N * B k x i j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
    _ = N * (B k x i i + B k x j j - 2 * B k x i j) := by ring

include horth in
/-- Two rows are at squared distance at most `2N`. -/
theorem E_le (hN : 0 < N) (i j : ℕ) (hi : i ∈ range n) (hj : j ∈ range n) (hij : i ≠ j) :
    E k x i j ≤ 2 * N := by
  have h := B_diff_sq n k x N horth i j
  have hsub : ({i, j} : Finset ℕ) ⊆ range n := by
    intro r hr
    rcases Finset.mem_insert.mp hr with h | h
    · rw [h]; exact hi
    · rw [Finset.mem_singleton.mp h]; exact hj
  have h2 : (B k x i i - B k x i j) ^ 2 + (B k x j i - B k x j j) ^ 2
      ≤ ∑ r ∈ range n, (B k x r i - B k x r j) ^ 2 := by
    rw [← Finset.sum_pair (f := fun r => (B k x r i - B k x r j) ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => sq_nonneg _
  have hE := E_eq k x i j
  have hc := B_comm k x j i
  have h0 := E_nonneg k x i j
  -- E² ≤ 2 ((a - b)² + (b - c)²) where E = (a - b) + (c - b)
  have h3 : (E k x i j) ^ 2 ≤ 2 * (N * E k x i j) := by
    have : (E k x i j) ^ 2 ≤ 2 * ((B k x i i - B k x i j) ^ 2 + (B k x j i - B k x j j) ^ 2) := by
      rw [hE, hc]
      nlinarith [sq_nonneg ((B k x i i - B k x i j) + (B k x i j - B k x j j))]
    linarith
  by_contra hcon
  have hgt : 2 * N < E k x i j := lt_of_not_ge hcon
  nlinarith

end abstract

end OLHDist

open Finset

namespace OLHDist

section abstract

variable (n k : ℕ) (x : ℕ → ℕ → ℤ) (N : ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range n, x i l * x i l' = if l = l' then N else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range n, x i l = 0)

include horth hsum in
theorem E_sum : ∑ i ∈ range n, ∑ j ∈ range n, E k x i j = 2 * n * (k * N) := by
  have ht := B_trace n k x N horth
  have hr := B_row_sum n k x hsum
  calc ∑ i ∈ range n, ∑ j ∈ range n, E k x i j
      = ∑ i ∈ range n, (n * B k x i i + k * N - 2 * 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_congr rfl fun j _ => E_eq k x i j]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hr i, ht]
        simp
    _ = 2 * n * (k * N) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ht]
        simp
        ring

include horth hsum in
theorem E_sq_sum : ∑ i ∈ range n, ∑ j ∈ range n, (E k x i j) ^ 2
    = 2 * n * (∑ i ∈ range n, (B k x i i) ^ 2) + 2 * (k * N) ^ 2 + 4 * (N * (k * N)) := by
  have ht := B_trace n k x N horth
  have hr := B_row_sum n k x hsum
  have hrow : ∀ i, ∑ j ∈ range n, (B k x i j) ^ 2 = N * B k x i i := by
    intro i
    have := B_mul n k x N horth i i
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [B_comm k x i j]; ring
  have inner : ∀ i ∈ range n, ∑ j ∈ range n, (E k x i j) ^ 2
      = n * (B k x i i) ^ 2 + (∑ j ∈ range n, (B k x j j) ^ 2) + 4 * (N * B k x i i)
        + 2 * (B k x i i * (k * N)) - 4 * (B k x i i * 0)
        - 4 * ∑ j ∈ range n, B k x j j * B k x i j := by
    intro i _
    calc ∑ j ∈ range n, (E k x i j) ^ 2
        = ∑ j ∈ range n, ((B k x i i) ^ 2 + (B k x j j) ^ 2 + 4 * (B k x i j) ^ 2
            + 2 * (B k x i i * B k x j j) - 4 * (B k x i i * B k x i j)
            - 4 * (B k x j j * B k x i j)) := by
          exact Finset.sum_congr rfl fun j _ => by rw [E_eq]; ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hrow i, hr i, ht]
          simp
  rw [Finset.sum_congr rfl inner]
  have hcross : ∑ i ∈ range n, ∑ j ∈ range n, B k x j j * B k x i j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => B_comm k x i j, hr j, mul_zero]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ht,
    hcross]
  simp
  ring

end abstract

end OLHDist

open Finset

namespace OLHDist

section abstract

variable (n k : ℕ) (x : ℕ → ℕ → ℤ) (N : ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range n, x i l * x i l' = if l = l' then N else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range n, x i l = 0)

include horth hsum in
/-- Two rows are at squared distance at most `2kN/n`. -/
theorem exists_close_pair (hN : 0 < N) (hk : k + 2 ≤ n) :
    ∃ i ∈ range n, ∃ j ∈ range n, i ≠ j ∧ n * E k x i j ≤ 2 * k * N := by
  by_contra hcon
  have hfar : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → 2 * k * N + 1 ≤ n * E k x i j := by
    intro i hi j hj hij
    by_contra h
    exact hcon ⟨i, hi, j, hj, hij, Int.lt_add_one_iff.mp (not_le.mp h)⟩
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnk : (0 : ℤ) < (n : ℤ) - k - 1 := by
    have : (k : ℤ) + 2 ≤ n := by exact_mod_cast hk
    linarith
  -- the terms of the double sum
  have hnn : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j →
      0 ≤ (n * E k x i j - (2 * k * N + 1)) * (2 * N - E k x i j) := by
    intro i hi j hj hij
    exact mul_nonneg (sub_nonneg.mpr (hfar i hi j hj hij))
      (sub_nonneg.mpr (E_le n k x N horth hN i j hi hj hij))
  have hrow : ∀ i ∈ range n, -(2 * k * N + 1) * (2 * N)
      ≤ ∑ j ∈ range n, (n * E k x i j - (2 * k * N + 1)) * (2 * N - E k x i j) := by
    intro i hi
    rw [← Finset.add_sum_erase (range n) _ hi, E_self]
    have : 0 ≤ ∑ j ∈ (range n).erase i, (n * E k x i j - (2 * k * N + 1)) * (2 * N - E k x i j) :=
      Finset.sum_nonneg fun j hj =>
        hnn i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
    linarith
  have hmain : (n : ℤ) * (-(2 * k * N + 1) * (2 * N))
      ≤ ∑ i ∈ range n, ∑ j ∈ range n, (n * E k x i j - (2 * k * N + 1)) * (2 * N - E k x i j) := by
    have := Finset.sum_le_sum hrow
    simpa using this
  have hexp : ∑ i ∈ range n, ∑ j ∈ range n, (n * E k x i j - (2 * k * N + 1)) * (2 * N - E k x i j)
      = (2 * n * N + (2 * k * N + 1)) * (∑ i ∈ range n, ∑ j ∈ range n, E k x i j)
        - n * (∑ i ∈ range n, ∑ j ∈ range n, (E k x i j) ^ 2)
        - (n : ℤ) * (n * ((2 * k * N + 1) * (2 * N))) := by
    calc ∑ i ∈ range n, ∑ j ∈ range n, (n * E k x i j - (2 * k * N + 1)) * (2 * N - E k x i j)
        = ∑ i ∈ range n, ∑ j ∈ range n, ((2 * n * N + (2 * k * N + 1)) * E k x i j
            - n * (E k x i j) ^ 2 - (2 * k * N + 1) * (2 * N)) := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring
  rw [hexp, E_sum n k x N horth hsum, E_sq_sum n k x N horth hsum] at hmain
  -- Cauchy: (kN)² ≤ n Σ a_i²
  have ht := B_trace n k x N horth
  have hc : ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2
      = (n : ℤ) ^ 2 * (∑ i ∈ range n, (B k x i i) ^ 2) - n * (k * N) ^ 2 := by
    calc ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2
        = ∑ i ∈ range n, ((n : ℤ) ^ 2 * (B k x i i) ^ 2 - 2 * n * (k * N) * B k x i i + (k * N) ^ 2) := by
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ht,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hc0 : 0 ≤ (n : ℤ) ^ 2 * (∑ i ∈ range n, (B k x i i) ^ 2) - n * (k * N) ^ 2 :=
    hc ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 < (n : ℤ) * N * ((n : ℤ) - k - 1) := mul_pos (mul_pos hn0 hN) hnk
  nlinarith [hpos, hc0, hmain]

end abstract

end OLHDist

open Finset

namespace OLHDist

section groups

variable (n k : ℕ) (x : ℕ → ℕ → ℤ) (N : ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range n, x i l * x i l' = if l = l' then N else 0)
variable (grp : ℕ → ℕ) (s : ℕ)
variable (hs : ∀ i ∈ range n, ∑ j ∈ range n, (if grp j = grp i then (1 : ℤ) else 0) = s)
variable (hg : ∀ l ∈ range k, ∀ i ∈ range n,
    ∑ j ∈ range n, (if grp j = grp i then x j l else 0) = 0)

/-- `s N` times the entry `(i, j)` of the difference of two projections. -/
def Rm (i j : ℕ) : ℤ :=
  s * N * (if j = i then 1 else 0) - N * (if grp j = grp i then 1 else 0) - s * B k x i j

include hg in
theorem group_row (i : ℕ) (hi : i ∈ range n) :
    ∑ j ∈ range n, (if grp j = grp i then (1 : ℤ) else 0) * B k x i j = 0 := by
  unfold B
  calc ∑ j ∈ range n, (if grp j = grp i then (1 : ℤ) else 0) * ∑ l ∈ range k, x i l * x j l
      = ∑ j ∈ range n, ∑ l ∈ range k, x i l * (if grp j = grp i then x j l else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : grp j = grp i <;> simp [h]
    _ = ∑ l ∈ range k, x i l * ∑ j ∈ range n, (if grp j = grp i then x j l else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun l hl => by rw [hg l hl i hi, mul_zero]

include horth hs hg in
theorem Rm_row (i : ℕ) (hi : i ∈ range n) :
    ∑ j ∈ range n, (Rm k x N grp s i j) ^ 2 = s * N * Rm k x N grp s i i := by
  have hrow : ∑ j ∈ range n, (B k x i j) ^ 2 = N * B k x i i := by
    rw [← B_mul n k x N horth i i]
    exact Finset.sum_congr rfl fun j _ => by rw [B_comm k x i j]; ring
  have hgr := group_row n k x grp hg i hi
  have hsi := hs i hi
  have hd1 : ∑ j ∈ range n, (if j = i then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_ite_eq' (range n) i (fun _ => (1 : ℤ))]; simp [hi]
  have hd2 : ∑ j ∈ range n, (if j = i then (1 : ℤ) else 0) * B k x i j = B k x i i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd hi h
  calc ∑ j ∈ range n, (Rm k x N grp s i j) ^ 2
      = ∑ j ∈ range n, ((s * N) ^ 2 * (if j = i then (1 : ℤ) else 0)
          + N ^ 2 * (if grp j = grp i then (1 : ℤ) else 0) + s ^ 2 * (B k x i j) ^ 2
          - 2 * s * N ^ 2 * (if j = i then (1 : ℤ) else 0)
          - 2 * s ^ 2 * N * ((if j = i then (1 : ℤ) else 0) * B k x i j)
          + 2 * s * N * ((if grp j = grp i then (1 : ℤ) else 0) * B k x i j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold Rm
        rcases eq_or_ne j i with rfl | hji
        · simp; ring
        · by_cases h : grp j = grp i <;> simp [hji, h] <;> ring
    _ = (s * N) ^ 2 * 1 + N ^ 2 * s + s ^ 2 * (N * B k x i i) - 2 * s * N ^ 2 * 1
          - 2 * s ^ 2 * N * B k x i i + 2 * s * N * 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hd1, hd2, hsi,
          hrow, hgr]
    _ = s * N * Rm k x N grp s i i := by
        unfold Rm; simp; ring

include horth hs hg in
/-- If the rows split into classes of `s` rows, with `s (n - k) = n`, and every column sums to zero on
every class, then two rows of the same class are at squared distance `2N` and two rows of different
classes at squared distance `2kN/n`. -/
theorem two_distances (hN : 0 < N) (hs0 : 0 < s) (hns : (s : ℤ) * ((n : ℤ) - k) = n) :
    ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j →
      (grp i = grp j → E k x i j = 2 * N) ∧ (grp i ≠ grp j → (n : ℤ) * E k x i j = 2 * k * N) := by
  have hsN : (0 : ℤ) < s * N := mul_pos (by exact_mod_cast hs0) hN
  have hs0' : (0 : ℤ) < s := by exact_mod_cast hs0
  have ht := B_trace n k x N horth
  -- the diagonal entries are non-negative and add up to zero
  have hdiag_nn : ∀ i ∈ range n, 0 ≤ Rm k x N grp s i i := by
    intro i hi
    have h := Rm_row n k x N horth grp s hs hg i hi
    have h0 : 0 ≤ ∑ j ∈ range n, (Rm k x N grp s i j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [h] at h0
    by_contra hneg
    have : Rm k x N grp s i i < 0 := lt_of_not_ge hneg
    nlinarith
  have hdiag_sum : ∑ i ∈ range n, Rm k x N grp s i i = 0 := by
    calc ∑ i ∈ range n, Rm k x N grp s i i
        = ∑ i ∈ range n, (s * N - N - s * B k x i i) := by
          exact Finset.sum_congr rfl fun i _ => by unfold Rm; simp
      _ = n * (s * N - N) - s * (k * N) := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ht, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring
      _ = N * (s * ((n : ℤ) - k) - n) := by ring
      _ = 0 := by rw [hns]; ring
  have hdiag : ∀ i ∈ range n, Rm k x N grp s i i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hdiag_nn).mp hdiag_sum
  have hall : ∀ i ∈ range n, ∀ j ∈ range n, Rm k x N grp s i j = 0 := by
    intro i hi j hj
    have h := Rm_row n k x N horth grp s hs hg i hi
    rw [hdiag i hi, mul_zero] at h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (Rm k x N grp s i j))).mp h j hj
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  intro i hi j hj hij
  have hii := hall i hi i hi
  have hjj := hall j hj j hj
  have hijz := hall i hi j hj
  unfold Rm at hii hjj hijz
  simp at hii hjj
  have hE := E_eq k x i j
  constructor
  · intro hgij
    simp [Ne.symm hij, hgij.symm] at hijz
    have : (s : ℤ) * E k x i j = s * (2 * N) := by rw [hE]; linarith
    exact mul_left_cancel₀ (ne_of_gt hs0') this
  · intro hgij
    simp [Ne.symm hij, Ne.symm hgij] at hijz
    have hsE : (s : ℤ) * E k x i j = 2 * N * (s - 1) := by
      rw [hE]
      rcases hijz with h | h
      · exact absurd h (ne_of_gt hs0)
      · rw [h]; linarith
    calc (n : ℤ) * E k x i j = (s * ((n : ℤ) - k)) * E k x i j := by rw [hns]
      _ = ((n : ℤ) - k) * (s * E k x i j) := by ring
      _ = ((n : ℤ) - k) * (2 * N * (s - 1)) := by rw [hsE]
      _ = 2 * N * (s * ((n : ℤ) - k)) - 2 * N * ((n : ℤ) - k) := by ring
      _ = 2 * N * n - 2 * N * ((n : ℤ) - k) := by rw [hns]
      _ = 2 * k * N := by ring

end groups

end OLHDist

open Finset

namespace OLHDist

/-! ## From lists to sums -/

theorem list_sum_range (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem dot_map (L : List ℕ) (f g : ℕ → ℤ) :
    OLH.dot (L.map f) (L.map g) = (L.map (fun i => f i * g i)).sum := by
  induction L with
  | nil => simp [OLH.dot]
  | cons a L ih => simp [OLH.dot, ih]

theorem range_map_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

theorem zipWith_map_same {α β : Type} (f : β → β → β) (g h : α → β) (L : List α) :
    List.zipWith f (L.map g) (L.map h) = L.map (fun a => f (g a) (h a)) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- The entry in row `i` and column `l`. -/
def ent (rows : List (List Int)) (i l : ℕ) : ℤ := (rows.getD i []).getD l 0

theorem col_eq (rows : List (List Int)) (n : ℕ) (hn : rows.length = n) (l : ℕ) :
    OLH.col rows l = (List.range n).map (fun i => ent rows i l) := by
  unfold OLH.col ent
  conv_lhs => rw [← range_map_getD rows []]
  rw [List.map_map, hn]
  rfl

theorem sum_levels (m : ℕ) (c : ℤ) : ∑ i ∈ range m, (2 * (i : ℤ) - c) = m * (m - 1) - m * c := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_levels_sq (m : ℕ) (c : ℤ) :
    3 * ∑ i ∈ range m, (2 * (i : ℤ) - c) * (2 * (i : ℤ) - c)
      = 2 * m * (m - 1) * (2 * m - 1) - 6 * c * m * (m - 1) + 3 * m * c ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- The squared length of a column. -/
def colN (n : ℕ) : ℤ := ∑ i ∈ range n, (2 * (i : ℤ) - ((n : ℤ) - 1)) * (2 * (i : ℤ) - ((n : ℤ) - 1))

theorem three_colN (n : ℕ) : 3 * colN n = n * ((n : ℤ) ^ 2 - 1) := by
  unfold colN; rw [sum_levels_sq]; ring

theorem levels_eq (n : ℕ) :
    OLH.levels n = (List.range n).map (fun (i : ℕ) => 2 * (i : ℤ) - ((n : ℤ) - 1)) := rfl

section olh

variable {n k : ℕ} {rows : List (List Int)} (h : OLH.IsOLH n k rows)

include h in
theorem olh_orth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range n, ent rows i l * ent rows i l' = if l = l' then colN n else 0 := by
  obtain ⟨hlen, _, hperm, horth⟩ := h
  intro l hl l' hl'
  have hl0 := Finset.mem_range.mp hl
  have hl0' := Finset.mem_range.mp hl'
  by_cases e : l = l'
  · subst e
    simp only [if_true]
    have hp := hperm l hl0
    have := (hp.map (fun v : ℤ => v * v)).sum_eq
    rw [col_eq rows n hlen l, levels_eq, List.map_map, List.map_map, list_sum_range, list_sum_range] at this
    simpa [colN, Function.comp] using this
  · simp only [if_neg e]
    have := horth l hl0 l' hl0' e
    rw [col_eq rows n hlen l, col_eq rows n hlen l', dot_map, list_sum_range] at this
    exact this

include h in
theorem olh_sum : ∀ l ∈ range k, ∑ i ∈ range n, ent rows i l = 0 := by
  obtain ⟨hlen, _, hperm, _⟩ := h
  intro l hl
  have hp := hperm l (Finset.mem_range.mp hl)
  have := hp.sum_eq
  rw [col_eq rows n hlen l, levels_eq, list_sum_range, list_sum_range, sum_levels] at this
  rw [this]; ring

include h in
theorem olh_sqdist (i j : ℕ) (hi : i < n) (hj : j < n) :
    OLH.sqdist (rows.getD i []) (rows.getD j []) = E k (ent rows) i j := by
  obtain ⟨hlen, hrow, _, _⟩ := h
  have hri : (rows.getD i []).length = k := by
    have hi' : i < rows.length := by omega
    have e : rows.getD i [] = rows[i] := by simp [List.getD_eq_getElem?_getD, hi']
    rw [e]
    exact hrow _ (List.getElem_mem hi')
  have hrj : (rows.getD j []).length = k := by
    have hj' : j < rows.length := by omega
    have e : rows.getD j [] = rows[j] := by simp [List.getD_eq_getElem?_getD, hj']
    rw [e]
    exact hrow _ (List.getElem_mem hj')
  unfold OLH.sqdist E ent
  have e1 : rows.getD i [] = (List.range k).map (fun l => (rows.getD i []).getD l 0) := by
    conv_lhs => rw [← range_map_getD (rows.getD i []) 0, hri]
  have e2 : rows.getD j [] = (List.range k).map (fun l => (rows.getD j []).getD l 0) := by
    conv_lhs => rw [← range_map_getD (rows.getD j []) 0, hrj]
  conv_lhs => rw [e1, e2]
  rw [zipWith_map_same, dot_map, list_sum_range]
  exact Finset.sum_congr rfl fun l _ => by ring

end olh

end OLHDist

open Finset

namespace OLHDist

theorem colN_pos (n : ℕ) (hn : 2 ≤ n) : 0 < colN n := by
  have h3 := three_colN n
  have h2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have : 0 < (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by nlinarith
  linarith

/-- **The distance bound.**  In an orthogonal Latin hypercube with `n` runs and `k ≤ n - 2` columns
(integer scaling) two runs are at squared distance at most `2kS/n`, where `S = n(n² - 1)/3`. -/
theorem maximin_bound (n k : ℕ) (rows : List (List Int)) (h : OLH.IsOLH n k rows) (hk : k + 2 ≤ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * OLH.sqdist (rows.getD i []) (rows.getD j []) ≤ 2 * k * ((n : ℤ) ^ 2 - 1) := by
  have hN := colN_pos n (by omega)
  obtain ⟨i, hi, j, hj, hij, hle⟩ :=
    exists_close_pair n k (ent rows) (colN n) (olh_orth h) (olh_sum h) hN hk
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  refine ⟨i, j, hi', hj', hij, ?_⟩
  rw [olh_sqdist h i j hi' hj']
  have h3 := three_colN n
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  have : (n : ℤ) * (3 * E k (ent rows) i j) ≤ n * (2 * k * ((n : ℤ) ^ 2 - 1)) := by nlinarith
  exact le_of_mul_le_mul_left this hn0

theorem getD_replicate_zero' : ∀ (k l : ℕ), (List.replicate k (0 : ℤ)).getD l 0 = 0 := by
  intro k
  induction k with
  | zero => intro l; simp
  | succ k ih =>
    intro l
    cases l with
    | zero => simp [List.replicate_succ]
    | succ l => simpa [List.replicate_succ] using ih l

theorem addVec_length (k : ℕ) : ∀ (a b : List ℤ), a.length = k → b.length = k →
    (OLH.addVec a b).length = k := by
  induction k with
  | zero =>
    intro a b ha hb
    have ha' : a = [] := List.length_eq_zero_iff.mp ha
    subst ha'; rfl
  | succ k ih =>
    intro a b ha hb
    match a, b, ha, hb with
    | x :: a, y :: b, ha, hb =>
      simp only [OLH.addVec, List.length_cons] at *
      rw [ih a b (by omega) (by omega)]

theorem addVec_getD (k : ℕ) : ∀ (a b : List ℤ) (l : ℕ), a.length = k → b.length = k →
    (OLH.addVec a b).getD l 0 = a.getD l 0 + b.getD l 0 := by
  induction k with
  | zero =>
    intro a b l ha hb
    have ha' : a = [] := List.length_eq_zero_iff.mp ha
    have hb' : b = [] := List.length_eq_zero_iff.mp hb
    subst ha' hb'; simp [OLH.addVec]
  | succ k ih =>
    intro a b l ha hb
    match a, b, ha, hb with
    | x :: a, y :: b, ha, hb =>
      cases l with
      | zero => simp [OLH.addVec]
      | succ l =>
        simp only [OLH.addVec, List.length_cons] at *
        simpa using ih a b l (by omega) (by omega)

theorem classVec_fold (rows : List (List Int)) (lab : List ℕ) (k c : ℕ) :
    ∀ (L : List ℕ) (acc : List ℤ), acc.length = k → (∀ j ∈ L, (rows.getD j []).length = k) →
      (L.foldl (fun acc j => if lab.getD j 0 = c then OLH.addVec acc (rows.getD j []) else acc) acc).length = k ∧
      ∀ l, (L.foldl (fun acc j => if lab.getD j 0 = c then OLH.addVec acc (rows.getD j []) else acc) acc).getD l 0
        = acc.getD l 0 + (L.map (fun j => if lab.getD j 0 = c then ent rows j l else 0)).sum := by
  intro L
  induction L with
  | nil => intro acc hacc _; simp [hacc]
  | cons j L ih =>
    intro acc hacc hL
    have hj := hL j (List.mem_cons_self)
    have hL' : ∀ j' ∈ L, (rows.getD j' []).length = k := fun j' hj' => hL j' (List.mem_cons_of_mem _ hj')
    rw [List.foldl_cons]
    by_cases hc : lab.getD j 0 = c
    · simp only [hc, if_true]
      obtain ⟨h1, h2⟩ := ih (OLH.addVec acc (rows.getD j [])) (addVec_length k _ _ hacc hj) hL'
      refine ⟨h1, fun l => ?_⟩
      rw [h2 l, addVec_getD k _ _ l hacc hj, List.map_cons, List.sum_cons, if_pos hc]
      unfold ent; ring
    · simp only [hc, if_false]
      obtain ⟨h1, h2⟩ := ih acc hacc hL'
      refine ⟨h1, fun l => ?_⟩
      rw [h2 l, List.map_cons, List.sum_cons, if_neg hc]
      ring

theorem groups_sound (rows : List (List Int)) (lab : List ℕ) (n k g s : ℕ)
    (h : OLH.IsOLH n k rows) (hc : OLH.GroupsOK rows lab n k g s) :
    (∀ i ∈ range n, ∑ j ∈ range n, (if lab.getD j 0 = lab.getD i 0 then (1 : ℤ) else 0) = s) ∧
    (∀ l ∈ range k, ∀ i ∈ range n,
      ∑ j ∈ range n, (if lab.getD j 0 = lab.getD i 0 then ent rows j l else 0) = 0) := by
  obtain ⟨hlt, hsz, hall⟩ := hc
  obtain ⟨hlen, hrow, _, _⟩ := h
  have hrl : ∀ j ∈ List.range n, (rows.getD j []).length = k := by
    intro j hj
    have hj' : j < rows.length := by rw [hlen]; exact List.mem_range.mp hj
    have e : rows.getD j [] = rows[j] := by simp [List.getD_eq_getElem?_getD, hj']
    rw [e]; exact hrow _ (List.getElem_mem hj')
  constructor
  · intro i hi
    have := hsz (lab.getD i 0) (hlt i (Finset.mem_range.mp hi))
    unfold OLH.classSize at this
    rw [list_sum_range] at this
    exact this
  · intro l _ i hi
    have hv := hall (lab.getD i 0) (hlt i (Finset.mem_range.mp hi))
    unfold OLH.classVec at hv
    have := (classVec_fold rows lab k (lab.getD i 0) (List.range n) (List.replicate k 0)
      (by simp) hrl).2 l
    rw [hv, list_sum_range, getD_replicate_zero', zero_add] at this
    exact this.symm

/-- **Two distances.**  Let the runs of an orthogonal Latin hypercube with `n` runs and `k` columns split
into `g = n - k` classes of `s` runs so that every column sums to zero on every class (`GroupsOK`).
Then two runs of the same class are at squared distance `2S` and two runs of different classes at
squared distance `2kS/n`, with `S = n(n² - 1)/3`.  So the bound of `maximin_bound` is attained. -/
theorem two_distances_olh (n k g s : ℕ) (rows : List (List Int)) (lab : List ℕ)
    (h : OLH.IsOLH n k rows) (hsg : s * g = n) (hkg : k + g = n)
    (hc : OLH.GroupsOK rows lab n k g s) :
    ∀ i j, i < n → j < n → i ≠ j →
      (lab.getD i 0 = lab.getD j 0 →
        3 * OLH.sqdist (rows.getD i []) (rows.getD j []) = 2 * n * ((n : ℤ) ^ 2 - 1)) ∧
      (lab.getD i 0 ≠ lab.getD j 0 →
        3 * OLH.sqdist (rows.getD i []) (rows.getD j []) = 2 * k * ((n : ℤ) ^ 2 - 1)) := by
  intro i j hi hj hij
  have hn2 : 2 ≤ n := by omega
  have hN := colN_pos n hn2
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0] at hsg; omega
    · exact h0
  have hns : (s : ℤ) * ((n : ℤ) - k) = n := by
    have h1 : (n : ℤ) - k = g := by
      have : ((k + g : ℕ) : ℤ) = n := by exact_mod_cast hkg
      push_cast at this; linarith
    rw [h1]; exact_mod_cast hsg
  obtain ⟨hs, hg⟩ := groups_sound rows lab n k g s h hc
  have := two_distances n k (ent rows) (colN n) (olh_orth h) (fun i => lab.getD i 0) s hs hg hN hs0 hns
    i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj) hij
  rw [olh_sqdist h i j hi hj]
  have h3 := three_colN n
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  constructor
  · intro hl
    have hE := this.1 hl
    rw [hE]; linarith
  · intro hl
    have hE := this.2 hl
    have : (n : ℤ) * (3 * E k (ent rows) i j) = n * (2 * k * ((n : ℤ) ^ 2 - 1)) := by
      calc (n : ℤ) * (3 * E k (ent rows) i j) = 3 * (n * E k (ent rows) i j) := by ring
        _ = 3 * (2 * k * colN n) := by rw [hE]
        _ = 2 * k * (3 * colN n) := by ring
        _ = 2 * k * (n * ((n : ℤ) ^ 2 - 1)) := by rw [h3]
        _ = n * (2 * k * ((n : ℤ) ^ 2 - 1)) := by ring
    exact mul_left_cancel₀ hn0 this

end OLHDist

#check @OLHDist.maximin_bound
#print axioms OLHDist.maximin_bound
#check @OLHDist.two_distances_olh
#print axioms OLHDist.two_distances_olh
