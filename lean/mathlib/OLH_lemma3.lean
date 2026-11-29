import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import OLH_circulant

/-!
# Lemma 3: no congruence obstruction

Let `q = 2m + 1 ≥ 5`, let `v ≥ 1`, and let `a` be a list of `q` odd integers that contains
`v`, `v + 2`, `-v` and `-v - 2`.  For an arrangement `x` of `a` let `P_x` be the vector
`(P_x(1), …, P_x(m))` of its periodic autocorrelations.  Then the integer combinations of the
differences `P_x - P_y`, over all arrangements `x` and `y` of `a`, are exactly the integer
vectors whose entries are divisible by 4 and add up to zero (`lemma3`).

Sequences are functions `ℕ → ℤ` read at the indices `0, …, q - 1`, and `P_x(s)` is
`OLHCirc.pcc q x x s`, the autocorrelation of Proposition 2 (`OLH_circulant.lean`).

* `IsArr a x`: the entries `x 0, …, x (q - 1)` are a rearrangement of the list `a`.
* `pvec m x`: the vector `(P_x(1), …, P_x(m))`, indexed by `Fin m`; the entry `i` is the lag `i + 1`.
* `diffs m a`: the set of the differences `P_x - P_y`.
* `target m`: the subgroup of the vectors whose entries are divisible by 4 and add up to zero.

The proof is the one of the paper.  One inclusion: `P_x(s) ≡ 2 Σ x - q (mod 4)` for a sequence of
odd numbers (`pcc_mod_four`), and `2 (P_x(1) + … + P_x(m)) = (Σ x)² - Σ x²` (`two_sum_lags`).
The other: exchanging the entries at the positions 0, 1, those at `s`, `s + 1`, or both, changes
`P` by a second difference that only depends on the four entries (`second_diff`, `cross_value`);
with `-v - 2, -v` and `v, v + 2` at these positions it is `4 (2 e_s - e_(s-1) - e_(s+1))`, or
`4 (e_m - e_(m-1))` for `s = m`; these vectors generate `target m` (`span_of_steps`).

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHLemma3

open OLHCirc Finset

/-! ## Sums over `0, …, q - 1` -/

theorem list_sum_eq (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ t ∈ range n, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

theorem pcc_eq (q : ℕ) (x y : ℕ → ℤ) (s : ℕ) :
    pcc q x y s = ∑ t ∈ range q, x t * y ((t + s) % q) := list_sum_eq _ _

theorem sum_shift (q : ℕ) (x : ℕ → ℤ) {s : ℕ} (hs : s ≤ q) :
    ∑ t ∈ range q, x ((t + s) % q) = ∑ t ∈ range q, x t := by
  rw [← list_sum_eq, ← list_sum_eq]
  exact sum_reindex (shift_perm q s hs) x

theorem sum_range_two_mul (m : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ range (2 * m), f k = ∑ k ∈ range m, f k + ∑ k ∈ range m, f (m + k) := by
  rw [two_mul]
  exact Finset.sum_range_add f m m

/-! ## Arrangements, the vector of autocorrelations, the target -/

/-- The entries `x 0, …, x (q - 1)` are a rearrangement of the list `a` of length `q`. -/
def IsArr (a : List ℤ) (x : ℕ → ℤ) : Prop := ((List.range a.length).map x).Perm a

/-- The vector `(P_x(1), …, P_x(m))` of a sequence of length `2m + 1`. -/
def pvec (m : ℕ) (x : ℕ → ℤ) : Fin m → ℤ := fun i => pcc (2 * m + 1) x x (i + 1)

/-- The differences `P_x - P_y` over all arrangements `x`, `y` of `a`. -/
def diffs (m : ℕ) (a : List ℤ) : Set (Fin m → ℤ) :=
  {w | ∃ x y, IsArr a x ∧ IsArr a y ∧ w = pvec m x - pvec m y}

/-- The integer vectors whose entries are divisible by 4 and add up to zero. -/
def target (m : ℕ) : AddSubgroup (Fin m → ℤ) where
  carrier := {w | (∀ i, (4 : ℤ) ∣ w i) ∧ ∑ i, w i = 0}
  zero_mem' := ⟨fun _ => dvd_zero _, by simp⟩
  add_mem' := by
    rintro w w' ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨fun i => dvd_add (h1 i) (h1' i), by simp [Finset.sum_add_distrib, h2, h2']⟩
  neg_mem' := by
    rintro w ⟨h1, h2⟩
    exact ⟨fun i => (dvd_neg).mpr (h1 i), by simp [h2]⟩

theorem mem_target {m : ℕ} {w : Fin m → ℤ} :
    w ∈ target m ↔ (∀ i, (4 : ℤ) ∣ w i) ∧ ∑ i, w i = 0 := Iff.rfl

theorem arr_sum {a : List ℤ} {x : ℕ → ℤ} (hx : IsArr a x) :
    ∑ t ∈ range a.length, x t = a.sum := by
  rw [← list_sum_eq]
  exact hx.sum_eq

theorem arr_sum_sq {a : List ℤ} {x : ℕ → ℤ} (hx : IsArr a x) :
    ∑ t ∈ range a.length, x t * x t = (a.map (fun z => z * z)).sum := by
  rw [← list_sum_eq]
  have h := (hx.map (fun z => z * z)).sum_eq
  rw [List.map_map] at h
  exact h

theorem arr_mem {a : List ℤ} {x : ℕ → ℤ} (hx : IsArr a x) {t : ℕ} (ht : t < a.length) :
    x t ∈ a :=
  hx.subset (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)

/-! ## The differences lie in the target -/

/-- For a sequence of odd numbers, `P_x(s) ≡ 2 Σ x - q (mod 4)`. -/
theorem pcc_mod_four (q : ℕ) (x : ℕ → ℤ) (hodd : ∀ t, t < q → Odd (x t)) {s : ℕ} (hs : s ≤ q)
    (hq : 0 < q) : (4 : ℤ) ∣ pcc q x x s - 2 * ∑ t ∈ range q, x t + q := by
  have e : pcc q x x s - 2 * ∑ t ∈ range q, x t + q =
      ∑ t ∈ range q, (x t - 1) * (x ((t + s) % q) - 1) := by
    have h1 := sum_shift q x hs
    have h2 : ∑ t ∈ range q, (x t - 1) * (x ((t + s) % q) - 1) =
        ∑ t ∈ range q, x t * x ((t + s) % q) - ∑ t ∈ range q, x t
          - ∑ t ∈ range q, x ((t + s) % q) + ∑ _t ∈ range q, (1 : ℤ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [h2, h1, pcc_eq]
    simp
    ring
  rw [e]
  apply Finset.dvd_sum
  intro t ht
  obtain ⟨k, hk⟩ := hodd t (mem_range.mp ht)
  obtain ⟨k', hk'⟩ := hodd ((t + s) % q) (Nat.mod_lt _ hq)
  rw [hk, hk']
  exact ⟨k * k', by ring⟩

/-- The autocorrelations at all lags add up to the square of the sum. -/
theorem sum_all_lags (q : ℕ) (x : ℕ → ℤ) :
    ∑ s ∈ range q, pcc q x x s = (∑ t ∈ range q, x t) ^ 2 := by
  simp only [pcc_eq]
  rw [Finset.sum_comm]
  have h : ∀ t ∈ range q, ∑ s ∈ range q, x t * x ((t + s) % q) = x t * ∑ u ∈ range q, x u := by
    intro t ht
    rw [← Finset.mul_sum]
    congr 1
    rw [← sum_shift q x (le_of_lt (mem_range.mp ht))]
    apply Finset.sum_congr rfl
    intro s _
    rw [Nat.add_comm]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, pow_two]

theorem pcc_zero (q : ℕ) (x : ℕ → ℤ) : pcc q x x 0 = ∑ t ∈ range q, x t * x t := by
  rw [pcc_eq]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Nat.add_zero, Nat.mod_eq_of_lt (mem_range.mp ht)]

/-- `2 (P_x(1) + … + P_x(m)) = (Σ x)² - Σ x²` for a sequence of length `2m + 1`. -/
theorem two_sum_lags (m : ℕ) (x : ℕ → ℤ) :
    2 * ∑ i ∈ range m, pcc (2 * m + 1) x x (i + 1) =
      (∑ t ∈ range (2 * m + 1), x t) ^ 2 - ∑ t ∈ range (2 * m + 1), x t * x t := by
  have h := sum_all_lags (2 * m + 1) x
  rw [Finset.sum_range_succ', pcc_zero,
    sum_range_two_mul m (fun k => pcc (2 * m + 1) x x (k + 1))] at h
  have h2 : ∑ k ∈ range m, pcc (2 * m + 1) x x (m + k + 1) =
      ∑ k ∈ range m, pcc (2 * m + 1) x x (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => pcc (2 * m + 1) x x (k + 1)) m]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [pac_symm (2 * m + 1) x (s := m + k + 1) (by omega) (by omega)]
    have e : 2 * m + 1 - (m + k + 1) = m - 1 - k + 1 := by omega
    rw [e]
  rw [h2] at h
  linarith

theorem diffs_subset (m : ℕ) (a : List ℤ) (hlen : a.length = 2 * m + 1)
    (hodd : ∀ z ∈ a, Odd z) : diffs m a ⊆ (target m : Set (Fin m → ℤ)) := by
  rintro w ⟨x, y, hx, hy, rfl⟩
  have hxs := arr_sum hx
  have hys := arr_sum hy
  have hxq := arr_sum_sq hx
  have hyq := arr_sum_sq hy
  rw [hlen] at hxs hys hxq hyq
  refine ⟨fun i => ?_, ?_⟩
  · have hi := i.isLt
    have h1 := pcc_mod_four (2 * m + 1) x
      (fun t ht => hodd _ (arr_mem hx (by rw [hlen]; exact ht))) (s := i + 1) (by omega) (by omega)
    have h2 := pcc_mod_four (2 * m + 1) y
      (fun t ht => hodd _ (arr_mem hy (by rw [hlen]; exact ht))) (s := i + 1) (by omega) (by omega)
    have h3 := dvd_sub h1 h2
    rw [hxs, hys] at h3
    have e : (pvec m x - pvec m y) i =
        (pcc (2 * m + 1) x x (i + 1) - 2 * a.sum + ((2 * m + 1 : ℕ) : ℤ)) -
          (pcc (2 * m + 1) y y (i + 1) - 2 * a.sum + ((2 * m + 1 : ℕ) : ℤ)) := by
      simp only [Pi.sub_apply, pvec]
      ring
    rw [e]
    exact h3
  · have ex := two_sum_lags m x
    have ey := two_sum_lags m y
    rw [hxs, hxq] at ex
    rw [hys, hyq] at ey
    have fx := Fin.sum_univ_eq_sum_range (fun i => pcc (2 * m + 1) x x (i + 1)) m
    have fy := Fin.sum_univ_eq_sum_range (fun i => pcc (2 * m + 1) y y (i + 1)) m
    have e : ∑ i, (pvec m x - pvec m y) i =
        ∑ i : Fin m, pcc (2 * m + 1) x x (i + 1) - ∑ i : Fin m, pcc (2 * m + 1) y y (i + 1) := by
      simp only [Pi.sub_apply, pvec, Finset.sum_sub_distrib]
    rw [e, fx, fy]
    linarith

/-! ## Exchanging two entries -/

/-- The sequence that is 1 at `i`, -1 at `j` and 0 elsewhere. -/
def delta (i j : ℕ) : ℕ → ℤ := fun t => if t = i then 1 else if t = j then -1 else 0

theorem delta_left (i j : ℕ) : delta i j i = 1 := by
  unfold delta
  simp

theorem delta_right {i j : ℕ} (h : i ≠ j) : delta i j j = -1 := by
  unfold delta
  simp [Ne.symm h]

theorem delta_ne {i j t : ℕ} (h1 : t ≠ i) (h2 : t ≠ j) : delta i j t = 0 := by
  unfold delta
  simp [h1, h2]

theorem sum_delta (q i j : ℕ) (hi : i < q) (hj : j < q) (hij : i ≠ j) (f : ℕ → ℤ) :
    ∑ t ∈ range q, delta i j t * f t = f i - f j := by
  have e : ∀ t ∈ range q, delta i j t * f t =
      (if t = i then f t else 0) - (if t = j then f t else 0) := by
    intro t _
    unfold delta
    split_ifs <;> first | (exfalso; omega) | ring1
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [hi, hj]

/-- The second difference of the quadratic form `P`. -/
theorem second_diff (q : ℕ) (x d g : ℕ → ℤ) (A B : ℤ) (s : ℕ) :
    pcc q (fun t => x t - A * d t - B * g t) (fun t => x t - A * d t - B * g t) s
      - pcc q (fun t => x t - A * d t) (fun t => x t - A * d t) s
      - pcc q (fun t => x t - B * g t) (fun t => x t - B * g t) s
      + pcc q x x s = A * B * (pcc q d g s + pcc q g d s) := by
  simp only [pcc_eq]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The coefficient of the lag `l` in `2 e_s - e_(s-1) - e_(s+1)`; for `s = m` the vector is
`e_m - e_(m-1)`. -/
def coef (m s l : ℕ) : ℤ :=
  (if l = s then 2 else 0) - (if l + 1 = s then 1 else 0) - (if l = s + 1 then 1 else 0)
    - (if s = m ∧ l = m then 1 else 0)

/-- The products of an entry at 0 or 1 with an entry at `s` or `s + 1`, by lag. -/
theorem cross_value (m s l : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ m) (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    pcc (2 * m + 1) (delta 0 1) (delta s (s + 1)) l +
      pcc (2 * m + 1) (delta s (s + 1)) (delta 0 1) l = coef m s l := by
  rw [pcc_eq, pcc_eq, sum_delta _ 0 1 (by omega) (by omega) (by omega),
    sum_delta _ s (s + 1) (by omega) (by omega) (by omega)]
  have e1 : (0 + l) % (2 * m + 1) = l := by
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (1 + l) % (2 * m + 1) = l + 1 := by
    rw [Nat.add_comm]
    exact Nat.mod_eq_of_lt (by omega)
  have e3 : (s + l) % (2 * m + 1) = s + l := Nat.mod_eq_of_lt (by omega)
  have d3 : delta 0 1 (s + l) = 0 := delta_ne (by omega) (by omega)
  rw [e1, e2, e3, d3]
  by_cases h : s + l = 2 * m
  · have e4 : (s + 1 + l) % (2 * m + 1) = 0 := by
      have e : s + 1 + l = 2 * m + 1 := by omega
      rw [e, Nat.mod_self]
    rw [e4, delta_left]
    unfold delta coef
    split_ifs <;> omega
  · have e4 : (s + 1 + l) % (2 * m + 1) = s + 1 + l := Nat.mod_eq_of_lt (by omega)
    have d4 : delta 0 1 (s + 1 + l) = 0 := delta_ne (by omega) (by omega)
    rw [e4, d4]
    unfold delta coef
    split_ifs <;> omega

/-- Exchange the entries at the positions `i` and `j`. -/
def sw (i j : ℕ) (x : ℕ → ℤ) : ℕ → ℤ :=
  fun t => if t = i then x j else if t = j then x i else x t

theorem sw_isArr {a : List ℤ} {x : ℕ → ℤ} (hx : IsArr a x) {i j : ℕ} (hi : i < a.length)
    (hj : j < a.length) : IsArr a (sw i j x) := by
  unfold IsArr
  have hσ : ((List.range a.length).map
      (fun t => if t = i then j else if t = j then i else t)).Perm (List.range a.length) := by
    apply perm_range_of_inj
    · intro t ht
      show (if t = i then j else if t = j then i else t) < a.length
      split_ifs <;> omega
    · intro t _ u _ h
      have h' : (if t = i then j else if t = j then i else t) =
          (if u = i then j else if u = j then i else u) := h
      split_ifs at h' <;> omega
  have h := perm_map_of hσ x
  have e : (List.range a.length).map (sw i j x) =
      (List.range a.length).map
        (fun t => x (if t = i then j else if t = j then i else t)) := by
    apply List.map_congr_left
    intro t _
    unfold sw
    split_ifs <;> rfl
  rw [e]
  exact h.trans hx

theorem sw_eq (i j : ℕ) (x : ℕ → ℤ) :
    sw i j x = fun t => x t - (x i - x j) * delta i j t := by
  funext t
  unfold sw delta
  split_ifs with h1 h2
  · subst h1
    ring
  · subst h2
    ring
  · ring

/-- The second difference for the exchanges at `0, 1` and at `s, s + 1` is in the group
generated by the differences, and its entries are `(x_0 - x_1)(x_s - x_(s+1))` times `coef`. -/
theorem D_mem (m : ℕ) (a : List ℤ) (hlen : a.length = 2 * m + 1) (x : ℕ → ℤ)
    (hx : IsArr a x) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ m) :
    (fun i : Fin m => (x 0 - x 1) * (x s - x (s + 1)) * coef m s (i + 1)) ∈
      AddSubgroup.closure (diffs m a) := by
  have h1 : IsArr a (sw 0 1 x) := sw_isArr hx (by omega) (by omega)
  have h2 : IsArr a (sw s (s + 1) x) := sw_isArr hx (by omega) (by omega)
  have h3 : IsArr a (sw 0 1 (sw s (s + 1) x)) := sw_isArr h2 (by omega) (by omega)
  have hmem : (pvec m (sw 0 1 (sw s (s + 1) x)) - pvec m (sw 0 1 x)) -
      (pvec m (sw s (s + 1) x) - pvec m x) ∈ AddSubgroup.closure (diffs m a) :=
    AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨_, _, h3, h1, rfl⟩)
      (AddSubgroup.subset_closure ⟨_, _, h2, hx, rfl⟩)
  have e1 : sw 0 1 x = fun t => x t - (x 0 - x 1) * delta 0 1 t := sw_eq 0 1 x
  have e2 : sw s (s + 1) x = fun t => x t - (x s - x (s + 1)) * delta s (s + 1) t :=
    sw_eq s (s + 1) x
  have e3 : sw 0 1 (sw s (s + 1) x) =
      fun t => x t - (x 0 - x 1) * delta 0 1 t - (x s - x (s + 1)) * delta s (s + 1) t := by
    have a0 : sw s (s + 1) x 0 = x 0 := by
      unfold sw
      split_ifs <;> first | (exfalso; omega) | rfl
    have a1 : sw s (s + 1) x 1 = x 1 := by
      unfold sw
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [sw_eq 0 1 (sw s (s + 1) x), a0, a1]
    funext t
    rw [e2]
    ring
  have hval : (pvec m (sw 0 1 (sw s (s + 1) x)) - pvec m (sw 0 1 x)) -
      (pvec m (sw s (s + 1) x) - pvec m x) =
      fun i : Fin m => (x 0 - x 1) * (x s - x (s + 1)) * coef m s (i + 1) := by
    funext i
    have hi := i.isLt
    have key := second_diff (2 * m + 1) x (delta 0 1) (delta s (s + 1)) (x 0 - x 1)
      (x s - x (s + 1)) (i + 1)
    rw [cross_value m s (i + 1) hs2 hsm (by omega) (by omega)] at key
    simp only [Pi.sub_apply, pvec]
    rw [e3, e1, e2]
    linarith
  rw [← hval]
  exact hmem

/-! ## An arrangement with the four values at given positions -/

theorem getD_append_lt (u v : List ℤ) (i : ℕ) (h : i < u.length) :
    (u ++ v).getD i 0 = u.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_append_at (u v : List ℤ) (n i : ℕ) (hn : u.length = n) :
    (u ++ v).getD (n + i) 0 = v.getD i 0 := by
  subst hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

theorem map_getD_range (L : List ℤ) :
    (List.range L.length).map (fun t => L.getD t 0) = L := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

theorem exists_arr (m : ℕ) (v : ℤ) (hv : 1 ≤ v) (a : List ℤ)
    (hlen : a.length = 2 * m + 1) (h1 : v ∈ a) (h2 : v + 2 ∈ a) (h3 : -v ∈ a)
    (h4 : -v - 2 ∈ a) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ m) :
    ∃ x, IsArr a x ∧ x 0 = -v - 2 ∧ x 1 = -v ∧ x s = v ∧ x (s + 1) = v + 2 := by
  have p1 := List.perm_cons_erase h4
  have m2 : -v ∈ a.erase (-v - 2) := (List.mem_erase_of_ne (by omega)).mpr h3
  have p2 := List.perm_cons_erase m2
  have m3 : v ∈ (a.erase (-v - 2)).erase (-v) :=
    (List.mem_erase_of_ne (by omega)).mpr ((List.mem_erase_of_ne (by omega)).mpr h1)
  have p3 := List.perm_cons_erase m3
  have m4 : v + 2 ∈ ((a.erase (-v - 2)).erase (-v)).erase v :=
    (List.mem_erase_of_ne (by omega)).mpr ((List.mem_erase_of_ne (by omega)).mpr
      ((List.mem_erase_of_ne (by omega)).mpr h2))
  have p4 := List.perm_cons_erase m4
  generalize hrest : (((a.erase (-v - 2)).erase (-v)).erase v).erase (v + 2) = rest at p4
  have pa : a.Perm ((-v - 2) :: (-v) :: v :: (v + 2) :: rest) :=
    p1.trans ((p2.trans ((p3.trans (p4.cons _)).cons _)).cons _)
  have hrl : rest.length + 4 = 2 * m + 1 := by
    have := pa.length_eq
    rw [hlen] at this
    simpa using this.symm
  let pre : List ℤ := [-v - 2, -v] ++ rest.take (s - 2)
  let post : List ℤ := [v, v + 2] ++ rest.drop (s - 2)
  have hpre : pre.length = s := by
    show ([-v - 2, -v] ++ rest.take (s - 2)).length = s
    rw [List.length_append, List.length_take]
    simp
    omega
  have pL : (pre ++ post).Perm a := by
    refine List.Perm.trans ?_ pa.symm
    show ([-v - 2, -v] ++ rest.take (s - 2) ++ ([v, v + 2] ++ rest.drop (s - 2))).Perm _
    have q1 : (rest.take (s - 2) ++ v :: (v + 2) :: rest.drop (s - 2)).Perm
        (v :: (v + 2) :: rest) := by
      refine List.perm_middle.trans (List.Perm.cons _ ?_)
      refine List.perm_middle.trans (List.Perm.cons _ ?_)
      rw [List.take_append_drop]
    simpa using q1
  have hL : (pre ++ post).length = a.length := pL.length_eq
  refine ⟨fun t => (pre ++ post).getD t 0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsArr
    rw [← hL, map_getD_range]
    exact pL
  · show (pre ++ post).getD 0 0 = -v - 2
    rw [getD_append_lt _ _ _ (by omega)]
    rfl
  · show (pre ++ post).getD 1 0 = -v
    rw [getD_append_lt _ _ _ (by omega)]
    rfl
  · show (pre ++ post).getD s 0 = v
    have := getD_append_at pre post s 0 hpre
    rw [Nat.add_zero] at this
    rw [this]
    rfl
  · show (pre ++ post).getD (s + 1) 0 = v + 2
    rw [getD_append_at pre post s 1 hpre]
    rfl

/-! ## The second differences generate the target -/

/-- `4 (e_s - e_(s-1))`, with the entry `i` at the lag `i + 1`. -/
def stepVec (m s : ℕ) : Fin m → ℤ :=
  fun i => 4 * ((if (i : ℕ) + 1 = s then 1 else 0) - (if (i : ℕ) + 2 = s then 1 else 0))

theorem sum_stepVec (m s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ m) : ∑ i, stepVec m s i = 0 := by
  have h := Fin.sum_univ_eq_sum_range
    (fun i => (4 : ℤ) * ((if i + 1 = s then 1 else 0) - (if i + 2 = s then 1 else 0))) m
  have e : ∑ i, stepVec m s i = ∑ i : Fin m,
      (4 : ℤ) * ((if (i : ℕ) + 1 = s then 1 else 0) - (if (i : ℕ) + 2 = s then 1 else 0)) := rfl
  rw [e, h, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have e1 : ∀ i ∈ range m, (if i + 1 = s then (1 : ℤ) else 0) = if i = s - 1 then 1 else 0 := by
    intro i _
    split_ifs <;> first | rfl | (exfalso; omega)
  have e2 : ∀ i ∈ range m, (if i + 2 = s then (1 : ℤ) else 0) = if i = s - 2 then 1 else 0 := by
    intro i _
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have b1 : s - 1 < m := by omega
  have b2 : s - 2 < m := by omega
  simp [b1, b2]

/-- A subgroup that contains the vectors `4 (e_s - e_(s-1))` contains the target. -/
theorem span_of_steps (m : ℕ) (C : AddSubgroup (Fin m → ℤ))
    (hE : ∀ s, 2 ≤ s → s ≤ m → stepVec m s ∈ C) :
    ∀ k, k ≤ m → ∀ w : Fin m → ℤ, (∀ i, (4 : ℤ) ∣ w i) → ∑ i, w i = 0 →
      (∀ i : Fin m, k ≤ (i : ℕ) → w i = 0) → w ∈ C := by
  intro k
  induction k with
  | zero =>
      intro _ w _ _ h0
      have e : w = 0 := funext (fun i => h0 i (Nat.zero_le _))
      rw [e]
      exact C.zero_mem
  | succ k ih =>
      intro hk w hdiv hsum hsupp
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have e : w = 0 := by
          funext i
          by_cases hi : (i : ℕ) = 0
          · have hs : ∑ j, w j = w i := by
              apply Finset.sum_eq_single i
              · intro j _ hj
                apply hsupp j
                have : (j : ℕ) ≠ (i : ℕ) := fun h => hj (Fin.ext h)
                omega
              · intro h
                exact absurd (Finset.mem_univ i) h
            rw [← hs]
            exact hsum
          · exact hsupp i (by omega)
        rw [e]
        exact C.zero_mem
      · obtain ⟨c, hc⟩ := hdiv ⟨k, by omega⟩
        have hEm : stepVec m (k + 1) ∈ C := hE (k + 1) (by omega) hk
        have hw' : w - c • stepVec m (k + 1) ∈ C := by
          apply ih (by omega)
          · intro i
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stepVec]
            exact dvd_sub (hdiv i) (Dvd.dvd.mul_left (dvd_mul_right 4 _) c)
          · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
              ← Finset.mul_sum]
            rw [hsum, sum_stepVec m (k + 1) (by omega) hk]
            ring
          · intro i hi
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stepVec]
            by_cases hik : (i : ℕ) = k
            · have ei : i = ⟨k, by omega⟩ := Fin.ext hik
              have hwi : w i = 4 * c := by
                rw [ei]
                exact hc
              rw [hwi]
              split_ifs <;> first | (exfalso; omega) | ring1
            · rw [hsupp i (by omega)]
              split_ifs <;> first | (exfalso; omega) | ring1
        have e : w = (w - c • stepVec m (k + 1)) + c • stepVec m (k + 1) := by abel
        rw [e]
        exact C.add_mem hw' (C.zsmul_mem hEm c)

/-! ## Lemma 3 -/

/-- **Lemma 3.**  Let `q = 2m + 1 ≥ 5` and `v ≥ 1`, and let `a` be a list of `q` odd integers
that contains `v`, `v + 2`, `-v` and `-v - 2`.  The group generated by the differences
`P_x - P_y` of the autocorrelation vectors of the arrangements of `a` is the group of the
integer vectors whose entries are divisible by 4 and add up to zero. -/
theorem lemma3 (m : ℕ) (_hm : 2 ≤ m) (v : ℤ) (hv : 1 ≤ v) (a : List ℤ)
    (hlen : a.length = 2 * m + 1) (hodd : ∀ z ∈ a, Odd z) (h1 : v ∈ a) (h2 : v + 2 ∈ a)
    (h3 : -v ∈ a) (h4 : -v - 2 ∈ a) :
    AddSubgroup.closure (diffs m a) = target m := by
  apply le_antisymm
  · exact (AddSubgroup.closure_le _).mpr (diffs_subset m a hlen hodd)
  · -- the vectors `4 coef m s`
    have hD : ∀ s, 2 ≤ s → s ≤ m →
        (fun i : Fin m => 4 * coef m s (i + 1)) ∈ AddSubgroup.closure (diffs m a) := by
      intro s hs2 hsm
      obtain ⟨x, hx, x0, x1, xs, xs1⟩ := exists_arr m v hv a hlen h1 h2 h3 h4 s hs2 hsm
      have h := D_mem m a hlen x hx s hs2 hsm
      rw [x0, x1, xs, xs1] at h
      have e : (-v - 2 - -v) * (v - (v + 2)) = (4 : ℤ) := by ring
      rw [e] at h
      exact h
    -- the vectors `4 (e_s - e_(s-1))`, by descending induction on `s`
    have hE : ∀ j s, 2 ≤ s → s ≤ m → m - s = j →
        stepVec m s ∈ AddSubgroup.closure (diffs m a) := by
      intro j
      induction j with
      | zero =>
          intro s hs2 hsm hj
          have hs : s = m := by omega
          have e : stepVec m s = fun i : Fin m => 4 * coef m s (i + 1) := by
            funext i
            have hi := i.isLt
            unfold stepVec coef
            split_ifs <;> omega
          rw [e]
          exact hD s hs2 hsm
      | succ j ih =>
          intro s hs2 hsm hj
          have e : stepVec m s =
              (fun i : Fin m => 4 * coef m s (i + 1)) + stepVec m (s + 1) := by
            funext i
            have hi := i.isLt
            simp only [Pi.add_apply]
            unfold stepVec coef
            split_ifs <;> omega
          rw [e]
          exact AddSubgroup.add_mem _ (hD s hs2 hsm) (ih (s + 1) (by omega) (by omega) (by omega))
    intro w hw
    obtain ⟨hdiv, hsum⟩ := mem_target.mp hw
    exact span_of_steps m _ (fun s hs2 hsm => hE (m - s) s hs2 hsm rfl) m le_rfl w hdiv hsum
      (fun i hi => absurd i.isLt (by omega))

/-- Lemma 3, vector by vector. -/
theorem lemma3_iff (m : ℕ) (hm : 2 ≤ m) (v : ℤ) (hv : 1 ≤ v) (a : List ℤ)
    (hlen : a.length = 2 * m + 1) (hodd : ∀ z ∈ a, Odd z) (h1 : v ∈ a) (h2 : v + 2 ∈ a)
    (h3 : -v ∈ a) (h4 : -v - 2 ∈ a) (w : Fin m → ℤ) :
    w ∈ AddSubgroup.closure (diffs m a) ↔ (∀ i, (4 : ℤ) ∣ w i) ∧ ∑ i, w i = 0 := by
  rw [lemma3 m hm v hv a hlen hodd h1 h2 h3 h4]
  exact mem_target

end OLHLemma3
