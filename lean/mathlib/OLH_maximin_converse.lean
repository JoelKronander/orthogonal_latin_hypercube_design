import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import OLH_maximin

/-!
# Theorem 5: the designs that attain the distance bound

`OLH_maximin.lean` proves that two runs of an orthogonal Latin hypercube with `n` runs and
`k ≤ n - 2` columns are at squared distance at most `2kS/n` (`maximin_bound`), and that the
bound is attained when the runs split into `n - k` classes of equal size on which every column
sums to zero (`two_distances_olh`).  This file proves the converse.

`attains_converse`: if every two runs are at squared distance at least `2kS/n`, then

* two runs are at squared distance `2S` or `2kS/n`;
* "equal, or at squared distance `2S`" (`SameClass`) is an equivalence relation on the runs;
* every class has `n / (n - k)` runs, so there are `n - k` classes;
* every column sums to zero on every class.

`below_bound_of_parity`: for an even number of runs the entries are odd, so a class on which a
column sums to zero has an even number of runs.  Hence a design with `n` even, `1 ≤ k < n`
and `2 (n - k) ∤ n` has two runs at squared distance less than `2kS/n`.
`below_bound_52_48`: this holds for every orthogonal Latin hypercube with 52 runs and 48
columns.

The proof keeps the equalities in the proof of the bound.  With `B` the matrix of inner
products of the runs and `J` the 0/1 matrix of `SameClass`, they give
`n B = n S I - (n - k) S J` (`B_J`); `B 1 = 0` then gives the size of a class, `B X = S X`
the sums over a class, and `B² = S B` gives `(n - k) J² = n J`, which makes the relation
transitive.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

open Finset

namespace OLHDist

/-! ## An entry of a design as a level -/

/-- The entry in row `u`, column `j` of a design with `q` runs is the level `2 (half q rows j u) - (q - 1)`. -/
def half (q : ℕ) (rows : List (List ℤ)) (j u : ℕ) : ℕ :=
  ((ent rows u j + ((q : ℤ) - 1)) / 2).toNat

theorem ent_eq {q p : ℕ} {rows : List (List ℤ)} (h : OLH.IsOLH q p rows) {j u : ℕ} (hj : j < p)
    (hu : u < q) :
    ent rows u j = 2 * (half q rows j u : ℤ) - ((q : ℤ) - 1) ∧ half q rows j u < q := by
  obtain ⟨hlen, _, hperm, _⟩ := h
  have hp := hperm j hj
  rw [col_eq rows q hlen j] at hp
  have hmem : ent rows u j ∈ OLH.levels q :=
    hp.subset (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
  rw [levels_eq] at hmem
  obtain ⟨i, hi, hie⟩ := List.mem_map.mp hmem
  have hi' := List.mem_range.mp hi
  have hie' : 2 * (i : ℤ) - ((q : ℤ) - 1) = ent rows u j := hie
  unfold half
  rw [← hie']
  constructor <;> omega

section converse

variable (n k : ℕ) (x : ℕ → ℕ → ℤ) (N : ℤ)

/-- 1 when the rows `i` and `j` are equal or at squared distance `2N`, and 0 otherwise. -/
def J (i j : ℕ) : ℤ := if i = j ∨ E k x i j = 2 * N then 1 else 0

theorem E_comm (i j : ℕ) : E k x i j = E k x j i := by
  unfold E
  exact Finset.sum_congr rfl fun l _ => by ring

theorem J_comm (i j : ℕ) : J k x N i j = J k x N j i := by
  unfold J
  rw [E_comm k x i j]
  have e : (i = j ∨ E k x j i = 2 * N) ↔ (j = i ∨ E k x j i = 2 * N) := by
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
  simp only [e]

theorem J_nonneg (i j : ℕ) : 0 ≤ J k x N i j := by
  unfold J
  split_ifs <;> decide

theorem J_zero_or_one (i j : ℕ) : J k x N i j = 0 ∨ J k x N i j = 1 := by
  unfold J
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sum_delta_left (i : ℕ) (hi : i ∈ range n) (f : ℕ → ℤ) :
    ∑ j ∈ range n, (if i = j then (1 : ℤ) else 0) * f j = f i := by
  have e : ∀ j ∈ range n, (if i = j then (1 : ℤ) else 0) * f j = if i = j then f j else 0 := by
    intro j _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  simp only [hi, ↓reduceIte]

variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range n, x i l * x i l' = if l = l' then N else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range n, x i l = 0)

include horth hsum in
/-- The two inequalities in the proof of the bound, as one identity. -/
theorem far_identity :
    ∑ i ∈ range n, ∑ j ∈ range n,
        (if i = j then (0 : ℤ) else (n * E k x i j - 2 * k * N) * (2 * N - E k x i j))
      + 2 * ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 = 0 := by
  have hE := E_sum n k x N horth hsum
  have hE2 := E_sq_sum n k x N horth hsum
  have ht := B_trace n k x N horth
  have h1 : ∀ i ∈ range n, ∑ j ∈ range n,
      (if i = j then (0 : ℤ) else (n * E k x i j - 2 * k * N) * (2 * N - E k x i j)) =
      (2 * N * n + 2 * k * N) * ∑ j ∈ range n, E k x i j - n * ∑ j ∈ range n, (E k x i j) ^ 2
        - n * (4 * k * N * N) + 4 * k * N * N := by
    intro i hi
    have e : ∀ j ∈ range n,
        (if i = j then (0 : ℤ) else (n * E k x i j - 2 * k * N) * (2 * N - E k x i j)) =
        ((2 * N * n + 2 * k * N) * E k x i j - n * (E k x i j) ^ 2 - 4 * k * N * N)
          + (if i = j then (1 : ℤ) else 0) * (4 * k * N * N) := by
      intro j _
      by_cases hij : i = j
      · subst hij
        rw [E_self]
        simp
      · simp only [hij, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_delta_left n i hi (fun _ => 4 * k * N * N)]
    simp
  have h2 : ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 =
      n * n * ∑ i ∈ range n, (B k x i i) ^ 2 - 2 * n * (k * N) * ∑ i ∈ range n, B k x i i
        + n * (k * N) ^ 2 := by
    have e : ∀ i ∈ range n, (n * B k x i i - k * N) ^ 2 =
        n * n * (B k x i i) ^ 2 - 2 * n * (k * N) * B k x i i + (k * N) ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  rw [Finset.sum_congr rfl h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hE, hE2, ht]
  simp
  ring

include horth hsum in
/-- If no two runs are closer than the bound: all runs have the same length, and two runs
are at one of two distances. -/
theorem far_consequences (hN : 0 < N)
    (hfar : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → 2 * k * N ≤ n * E k x i j) :
    (∀ i ∈ range n, n * B k x i i = k * N) ∧
    (∀ i ∈ range n, ∀ j ∈ range n, i ≠ j →
      n * E k x i j = 2 * k * N ∨ E k x i j = 2 * N) := by
  have hid := far_identity n k x N horth hsum
  have hT : ∀ i ∈ range n, ∀ j ∈ range n,
      0 ≤ (if i = j then (0 : ℤ) else (n * E k x i j - 2 * k * N) * (2 * N - E k x i j)) := by
    intro i hi j hj
    split_ifs with hij
    · exact le_refl 0
    · exact mul_nonneg (by linarith [hfar i hi j hj hij])
        (by linarith [E_le n k x N horth hN i j hi hj hij])
  have hT1 : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n,
      (if i = j then (0 : ℤ) else (n * E k x i j - 2 * k * N) * (2 * N - E k x i j)) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => hT i hi j hj
  have hS1 : 0 ≤ ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hT0 : ∑ i ∈ range n, ∑ j ∈ range n,
      (if i = j then (0 : ℤ) else (n * E k x i j - 2 * k * N) * (2 * N - E k x i j)) = 0 := by
    linarith
  have hS0 : ∑ i ∈ range n, (n * B k x i i - k * N) ^ 2 = 0 := by linarith
  constructor
  · intro i hi
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hS0 i hi
    have h2 : n * B k x i i - k * N = 0 := by
      rcases mul_eq_zero.mp (by rw [← pow_two]; exact h1 :
        (n * B k x i i - k * N) * (n * B k x i i - k * N) = 0) with h | h <;> exact h
    linarith
  · intro i hi j hj hij
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => Finset.sum_nonneg fun j hj => hT i hi j hj)).mp hT0 i hi
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hT i hi j hj)).mp h1 j hj
    simp only [hij, ↓reduceIte] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · left
      linarith
    · right
      linarith

include horth hsum in
/-- `n B = n N I - (n - k) N J`. -/
theorem B_J (hN : 0 < N) (hk : k < n)
    (hfar : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → 2 * k * N ≤ n * E k x i j) :
    ∀ i ∈ range n, ∀ j ∈ range n,
      n * B k x i j = n * N * (if i = j then (1 : ℤ) else 0) - ((n : ℤ) - k) * N * J k x N i j := by
  obtain ⟨hd, hdi⟩ := far_consequences n k x N horth hsum hN hfar
  have hkn : (k : ℤ) < n := by exact_mod_cast hk
  intro i hi j hj
  by_cases hij : i = j
  · subst hij
    have hJ : J k x N i i = 1 := by
      unfold J
      simp
    rw [hJ]
    simp only [↓reduceIte]
    linarith [hd i hi]
  · have he : n * E k x i j = n * B k x i i + n * B k x j j - 2 * (n * B k x i j) := by
      rw [E_eq]
      ring
    have h1 := hd i hi
    have h2 := hd j hj
    simp only [hij, ↓reduceIte]
    rcases hdi i hi j hj hij with h | h
    · have hne : E k x i j ≠ 2 * N := by
        intro h2N
        rw [h2N] at h
        have : ((n : ℤ) - k) * N = 0 := by linarith
        rcases mul_eq_zero.mp this with z | z <;> linarith
      have hJ : J k x N i j = 0 := by
        unfold J
        split_ifs with hc
        · rcases hc with hc | hc
          · exact absurd hc hij
          · exact absurd hc hne
        · rfl
      rw [hJ]
      linarith
    · have hJ : J k x N i j = 1 := by
        unfold J
        split_ifs with hc
        · rfl
        · exact absurd (Or.inr h) hc
      rw [hJ]
      rw [h] at he
      linarith

include horth hsum in
/-- Every class has `n / (n - k)` runs. -/
theorem class_size (hN : 0 < N) (hk : k < n)
    (hfar : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → 2 * k * N ≤ n * E k x i j) :
    ∀ i ∈ range n, ((n : ℤ) - k) * ∑ j ∈ range n, J k x N i j = n := by
  intro i hi
  have hK := B_J n k x N horth hsum hN hk hfar
  have hr := B_row_sum n k x hsum i
  have e : ∑ j ∈ range n, n * B k x i j =
      ∑ j ∈ range n, (n * N * ((if i = j then (1 : ℤ) else 0) * 1)
        - ((n : ℤ) - k) * N * J k x N i j) :=
    Finset.sum_congr rfl fun j hj => by rw [hK i hi j hj]; ring
  rw [← Finset.mul_sum, hr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_delta_left n i hi (fun _ => 1)] at e
  have h0 : N * (((n : ℤ) - k) * ∑ j ∈ range n, J k x N i j - n) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h <;> linarith

include horth in
theorem B_x (i l : ℕ) (hl : l ∈ range k) :
    ∑ j ∈ range n, B k x i j * x j l = N * x i l := by
  unfold B
  calc ∑ j ∈ range n, (∑ l' ∈ range k, x i l' * x j l') * x j l
      = ∑ j ∈ range n, ∑ l' ∈ range k, x i l' * (x j l' * x j l) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l' _ => by ring
    _ = ∑ l' ∈ range k, x i l' * ∑ j ∈ range n, x j l' * x j l := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l' _ => by rw [Finset.mul_sum]
    _ = ∑ l' ∈ range k, (if l = l' then (1 : ℤ) else 0) * (N * x i l') := by
        refine Finset.sum_congr rfl fun l' hl' => ?_
        rw [horth l' hl' l hl]
        by_cases h : l' = l
        · subst h
          simp
          ring
        · have h' : ¬ l = l' := fun e => h e.symm
          simp [h, h']
    _ = N * x i l := sum_delta_left k l hl (fun l' => N * x i l')

include horth hsum in
/-- Every column sums to zero on every class. -/
theorem class_sum (hN : 0 < N) (hk : k < n)
    (hfar : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → 2 * k * N ≤ n * E k x i j) :
    ∀ i ∈ range n, ∀ l ∈ range k, ∑ j ∈ range n, J k x N i j * x j l = 0 := by
  intro i hi l hl
  have hK := B_J n k x N horth hsum hN hk hfar
  have hb := B_x n k x N horth i l hl
  have e : ∑ j ∈ range n, (n * B k x i j) * x j l =
      ∑ j ∈ range n, (n * N * ((if i = j then (1 : ℤ) else 0) * x j l)
        - ((n : ℤ) - k) * N * (J k x N i j * x j l)) :=
    Finset.sum_congr rfl fun j hj => by rw [hK i hi j hj]; ring
  have e0 : ∑ j ∈ range n, (n * B k x i j) * x j l = n * (N * x i l) := by
    rw [← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e0, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_delta_left n i hi (fun j => x j l)] at e
  have hkn : (0 : ℤ) < (n : ℤ) - k := by
    have : (k : ℤ) < n := by exact_mod_cast hk
    linarith
  have h0 : ((n : ℤ) - k) * N * ∑ j ∈ range n, J k x N i j * x j l = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · exfalso
    have := mul_pos hkn hN
    linarith
  · exact h

include horth hsum in
/-- `(n - k) J² = n J`. -/
theorem J_sq (hN : 0 < N) (hk : k < n)
    (hfar : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → 2 * k * N ≤ n * E k x i j) :
    ∀ i ∈ range n, ∀ l ∈ range n,
      ((n : ℤ) - k) * ∑ r ∈ range n, J k x N i r * J k x N r l = n * J k x N i l := by
  intro i hi l hl
  have hK := B_J n k x N horth hsum hN hk hfar
  have hm := B_mul n k x N horth i l
  -- `Σ_r (n B_ri) (n B_rl) = n N (n B_il)`
  have e1 : ∑ r ∈ range n, (n * B k x i r) * (n * B k x r l) = n * N * (n * B k x i l) := by
    have e : ∀ r ∈ range n, (n * B k x i r) * (n * B k x r l) =
        n * n * (B k x r i * B k x r l) := by
      intro r _
      rw [B_comm k x i r]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hm]
    ring
  have e2 : ∑ r ∈ range n, (n * B k x i r) * (n * B k x r l) =
      n * N * (n * N) * ∑ r ∈ range n, (if i = r then (1 : ℤ) else 0) * (if r = l then (1 : ℤ) else 0)
      - n * N * (((n : ℤ) - k) * N) * ∑ r ∈ range n, (if i = r then (1 : ℤ) else 0) * J k x N r l
      - ((n : ℤ) - k) * N * (n * N) * ∑ r ∈ range n, (if l = r then (1 : ℤ) else 0) * J k x N i r
      + ((n : ℤ) - k) * N * (((n : ℤ) - k) * N) * ∑ r ∈ range n, J k x N i r * J k x N r l := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hK i hi r hr, hK r hr l hl]
    have e : (if r = l then (1 : ℤ) else 0) = if l = r then (1 : ℤ) else 0 := by
      by_cases h : r = l
      · subst h
        simp
      · have h' : ¬ l = r := fun e => h e.symm
        simp [h, h']
    rw [e]
    ring
  rw [sum_delta_left n i hi (fun r => if r = l then (1 : ℤ) else 0),
    sum_delta_left n i hi (fun r => J k x N r l),
    sum_delta_left n l hl (fun r => J k x N i r), e1, hK i hi l hl] at e2
  have hkn : (0 : ℤ) < (n : ℤ) - k := by
    have : (k : ℤ) < n := by exact_mod_cast hk
    linarith
  have h0 : (((n : ℤ) - k) * N * N) *
      (((n : ℤ) - k) * ∑ r ∈ range n, J k x N i r * J k x N r l - n * J k x N i l) = 0 := by
    linear_combination (-1 : ℤ) * e2
  rcases mul_eq_zero.mp h0 with h | h
  · exfalso
    have := mul_pos (mul_pos hkn hN) hN
    linarith
  · linarith

include horth hsum in
/-- The relation is transitive. -/
theorem J_trans (hN : 0 < N) (hk : k < n)
    (hfar : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → 2 * k * N ≤ n * E k x i j) :
    ∀ i ∈ range n, ∀ j ∈ range n, ∀ l ∈ range n,
      J k x N i j = 1 → J k x N j l = 1 → J k x N i l = 1 := by
  intro i hi j hj l hl h1 h2
  have hs := J_sq n k x N horth hsum hN hk hfar i hi l hl
  have hge : (1 : ℤ) ≤ ∑ r ∈ range n, J k x N i r * J k x N r l := by
    have hle := Finset.single_le_sum
      (f := fun r => J k x N i r * J k x N r l)
      (fun r _ => mul_nonneg (J_nonneg k x N i r) (J_nonneg k x N r l)) hj
    have e : J k x N i j * J k x N j l = 1 := by rw [h1, h2]; norm_num
    linarith
  have hkn : (0 : ℤ) < (n : ℤ) - k := by
    have : (k : ℤ) < n := by exact_mod_cast hk
    linarith
  rcases J_zero_or_one k x N i l with z | z
  · exfalso
    rw [z, mul_zero] at hs
    nlinarith
  · exact z

end converse

/-! ## For a design -/

/-- Two runs are equal or at squared distance `2S`, where `3S = n(n² - 1)`. -/
def SameClass (n : ℕ) (rows : List (List ℤ)) (i j : ℕ) : Prop :=
  i = j ∨ 3 * OLH.sqdist (rows.getD i []) (rows.getD j []) = 2 * n * ((n : ℤ) ^ 2 - 1)

section design

variable {n k : ℕ} {rows : List (List ℤ)} (h : OLH.IsOLH n k rows)

include h in
theorem sameClass_iff (hn : 0 < n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    SameClass n rows i j ↔ J k (ent rows) (colN n) i j = 1 := by
  unfold SameClass J
  rw [olh_sqdist h i j hi hj]
  have h3 := three_colN n
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have e : 3 * E k (ent rows) i j = 2 * n * ((n : ℤ) ^ 2 - 1) ↔
      E k (ent rows) i j = 2 * colN n := by
    constructor
    · intro e1
      linarith
    · intro e1
      rw [e1]
      linarith
  rw [e]
  split_ifs with hc
  · exact ⟨fun _ => rfl, fun _ => hc⟩
  · exact ⟨fun h' => absurd h' hc, fun h' => by norm_num at h'⟩

include h in
/-- The abstract hypothesis from the distances of a design. -/
theorem far_of_design (hn : 0 < n)
    (hfar : ∀ i j, i < n → j < n → i ≠ j →
      2 * k * ((n : ℤ) ^ 2 - 1) ≤ 3 * OLH.sqdist (rows.getD i []) (rows.getD j [])) :
    ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → 2 * k * colN n ≤ n * E k (ent rows) i j := by
  intro i hi j hj hij
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have h1 := hfar i j hi' hj' hij
  rw [olh_sqdist h i j hi' hj'] at h1
  have h3 := three_colN n
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have h2 : (n : ℤ) * (2 * k * ((n : ℤ) ^ 2 - 1)) ≤ n * (3 * E k (ent rows) i j) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hn0)
  have e : (n : ℤ) * (2 * k * ((n : ℤ) ^ 2 - 1)) = 3 * (2 * k * colN n) := by
    rw [show (3 : ℤ) * (2 * k * colN n) = 2 * k * (3 * colN n) by ring, h3]
    ring
  linarith

include h in
/-- The converse, with the classes given by the 0/1 matrix `J`. -/
theorem attains_J (hn2 : 2 ≤ n) (hk : k < n)
    (hfar : ∀ i j, i < n → j < n → i ≠ j →
      2 * k * ((n : ℤ) ^ 2 - 1) ≤ 3 * OLH.sqdist (rows.getD i []) (rows.getD j [])) :
    (∀ i j, i < n → j < n → ¬ SameClass n rows i j →
      3 * OLH.sqdist (rows.getD i []) (rows.getD j []) = 2 * k * ((n : ℤ) ^ 2 - 1)) ∧
    (∀ i j l, i < n → j < n → l < n →
      SameClass n rows i j → SameClass n rows j l → SameClass n rows i l) ∧
    (∀ i, i < n → ((n : ℤ) - k) * ∑ j ∈ range n, J k (ent rows) (colN n) i j = n) ∧
    (∀ i l, i < n → l < k →
      ∑ j ∈ range n, J k (ent rows) (colN n) i j * ent rows j l = 0) := by
  have hn : 0 < n := by omega
  have hN := colN_pos n hn2
  have hf := far_of_design h hn hfar
  have ho := olh_orth h
  have hs := olh_sum h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj hns
    have hij : i ≠ j := fun e => hns (Or.inl e)
    obtain ⟨_, hdi⟩ := far_consequences n k (ent rows) (colN n) ho hs hN hf
    have h3 := three_colN n
    rcases hdi i (mem_range.mpr hi) j (mem_range.mpr hj) hij with h1 | h1
    · rw [olh_sqdist h i j hi hj]
      have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
      have e : (n : ℤ) * (3 * E k (ent rows) i j) = n * (2 * k * ((n : ℤ) ^ 2 - 1)) := by
        calc (n : ℤ) * (3 * E k (ent rows) i j) = 3 * (n * E k (ent rows) i j) := by ring
          _ = 3 * (2 * k * colN n) := by rw [h1]
          _ = 2 * k * (3 * colN n) := by ring
          _ = 2 * k * (n * ((n : ℤ) ^ 2 - 1)) := by rw [h3]
          _ = n * (2 * k * ((n : ℤ) ^ 2 - 1)) := by ring
      exact mul_left_cancel₀ (ne_of_gt hn0) e
    · exfalso
      apply hns
      right
      rw [olh_sqdist h i j hi hj, h1]
      linarith
  · intro i j l hi hj hl h1 h2
    rw [sameClass_iff h hn hi hl]
    exact J_trans n k (ent rows) (colN n) ho hs hN hk hf i (mem_range.mpr hi) j
      (mem_range.mpr hj) l (mem_range.mpr hl) ((sameClass_iff h hn hi hj).mp h1)
      ((sameClass_iff h hn hj hl).mp h2)
  · intro i hi
    exact class_size n k (ent rows) (colN n) ho hs hN hk hf i (mem_range.mpr hi)
  · intro i l hi hl
    exact class_sum n k (ent rows) (colN n) ho hs hN hk hf i (mem_range.mpr hi) l
      (mem_range.mpr hl)

open Classical in
include h in
/-- **The converse of Proposition 6 (b).**  If no two runs are closer than the bound `2kS/n`,
then two runs that are not in the same class are at squared distance `2kS/n` (and two
different runs of the same class at squared distance `2S`, by the definition of `SameClass`),
the relation `SameClass` is transitive, every class has `n / (n - k)` runs, and every column
sums to zero on every class. -/
theorem attains_converse (hn2 : 2 ≤ n) (hk : k < n)
    (hfar : ∀ i j, i < n → j < n → i ≠ j →
      2 * k * ((n : ℤ) ^ 2 - 1) ≤ 3 * OLH.sqdist (rows.getD i []) (rows.getD j [])) :
    (∀ i j, i < n → j < n → ¬ SameClass n rows i j →
      3 * OLH.sqdist (rows.getD i []) (rows.getD j []) = 2 * k * ((n : ℤ) ^ 2 - 1)) ∧
    (∀ i j l, i < n → j < n → l < n →
      SameClass n rows i j → SameClass n rows j l → SameClass n rows i l) ∧
    (∀ i, i < n → (n - k) * ((range n).filter (fun j => SameClass n rows i j)).card = n) ∧
    (∀ i l, i < n → l < k →
      ∑ j ∈ (range n).filter (fun j => SameClass n rows i j), ent rows j l = 0) := by
  have hn : 0 < n := by omega
  obtain ⟨h1, h2, h3, h4⟩ := attains_J h hn2 hk hfar
  have hJ : ∀ i, i < n → ∀ j ∈ range n,
      J k (ent rows) (colN n) i j = if SameClass n rows i j then 1 else 0 := by
    intro i hi j hj
    by_cases hc : SameClass n rows i j
    · simp only [hc, ↓reduceIte]
      exact (sameClass_iff h hn hi (mem_range.mp hj)).mp hc
    · simp only [hc, ↓reduceIte]
      rcases J_zero_or_one k (ent rows) (colN n) i j with z | z
      · exact z
      · exact absurd ((sameClass_iff h hn hi (mem_range.mp hj)).mpr z) hc
  refine ⟨h1, h2, ?_, ?_⟩
  · intro i hi
    have e := h3 i hi
    rw [Finset.sum_congr rfl (hJ i hi), Finset.sum_boole] at e
    have e2 : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Nat.cast_sub (le_of_lt hk)
    rw [← e2] at e
    exact_mod_cast e
  · intro i l hi hl
    have e := h4 i l hi hl
    rw [Finset.sum_filter]
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro j hj
    rw [hJ i hi j hj]
    split_ifs <;> simp

include h in
/-- **Parity.**  For an even number of runs every entry is odd, so a class on which a column
sums to zero has an even number of runs.  If `2 (n - k)` does not divide `n`, two runs are
closer than the bound. -/
theorem below_bound_of_parity (hn2 : n % 2 = 0) (hk1 : 1 ≤ k) (hk : k < n)
    (hdiv : ¬ 2 * (n - k) ∣ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * OLH.sqdist (rows.getD i []) (rows.getD j []) < 2 * k * ((n : ℤ) ^ 2 - 1) := by
  by_contra hcon
  have hfar : ∀ i j, i < n → j < n → i ≠ j →
      2 * k * ((n : ℤ) ^ 2 - 1) ≤ 3 * OLH.sqdist (rows.getD i []) (rows.getD j []) := by
    intro i j hi hj hij
    by_contra hlt
    exact hcon ⟨i, j, hi, hj, hij, lt_of_not_ge hlt⟩
  obtain ⟨_, _, hsize, hsumz⟩ := attains_J h (by omega) hk hfar
  have hs0 := hsize 0 (by omega)
  have hz := hsumz 0 0 (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) = 2 * m := ⟨((n / 2 : ℕ) : ℤ), by
    have e : n = 2 * (n / 2) := by omega
    exact_mod_cast e⟩
  have hodd : ∀ j ∈ range n, (2 : ℤ) ∣
      J k (ent rows) (colN n) 0 j * ent rows j 0 - J k (ent rows) (colN n) 0 j := by
    intro j hj
    have he := (ent_eq h (j := 0) (u := j) (by omega) (mem_range.mp hj)).1
    rw [he, hm]
    exact ⟨J k (ent rows) (colN n) 0 j * ((half n rows 0 j : ℤ) - m), by ring⟩
  have h2 := Finset.dvd_sum hodd
  rw [Finset.sum_sub_distrib, hz, zero_sub] at h2
  obtain ⟨c, hc⟩ := (dvd_neg).mp h2
  rw [hc] at hs0
  apply hdiv
  have e2 : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Nat.cast_sub (le_of_lt hk)
  have hd : ((2 * (n - k) : ℕ) : ℤ) ∣ (n : ℤ) := ⟨c, by
    push_cast
    rw [e2]
    linarith⟩
  exact_mod_cast hd

include h in
/-- A design with `n - 4` columns and an even number of runs attains the bound only if
`8` divides `n`. -/
theorem below_bound_sub_four (hk : k + 4 = n) (hn2 : n % 2 = 0) (h8 : n % 8 ≠ 0) (hn6 : 6 ≤ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * OLH.sqdist (rows.getD i []) (rows.getD j []) < 2 * k * ((n : ℤ) ^ 2 - 1) := by
  apply below_bound_of_parity h hn2 (by omega) (by omega)
  have e : n - k = 4 := by omega
  rw [e]
  omega

end design

/-- **52 runs.**  Every orthogonal Latin hypercube with 52 runs and 48 columns has two runs at
squared distance less than `2kS/n`. -/
theorem below_bound_52_48 {rows : List (List ℤ)} (h : OLH.IsOLH 52 48 rows) :
    ∃ i j, i < 52 ∧ j < 52 ∧ i ≠ j ∧
      3 * OLH.sqdist (rows.getD i []) (rows.getD j []) < 2 * (48 : ℕ) * (((52 : ℕ) : ℤ) ^ 2 - 1) :=
  below_bound_sub_four h (by decide) (by decide) (by decide) (by decide)

end OLHDist
