import Theorem3.Sum

/-!
# The weights `p`, `q` of the rule

`weights r = (p, q)`: start `([1], [2])`; one step with `L = 4^(length p)` is
`p' = p ++ L q`, `q' = L p ++ (-q)`.  After `r` steps both lists have length `2^r`.

* `weights_abs` (W1): the absolute values of `p ++ q` are `1, 2, 4, ..., 2^(2^(r+1) - 1)` in some order.
* `weights_corr` (W2): for every lag `t ≥ 1`, `Σ_e p_e p_(e+t) + Σ_e q_e q_(e+t) = 0`.

Core Lean only.
-/
namespace OLH

/-- The weights `x` placed at the positions `s, s+1, ...`. -/
def wl : List Int → Nat → List (Int × Nat)
  | [], _ => []
  | a :: x, s => (a, s) :: wl x (s + 1)

theorem wl_append : ∀ (x y : List Int) (s : Nat), wl (x ++ y) s = wl x s ++ wl y (s + x.length)
  | [], y, s => by simp [wl]
  | a :: x, y, s => by
      simp only [List.cons_append, wl, List.length_cons, wl_append x y (s + 1)]
      have : s + 1 + x.length = s + (x.length + 1) := by omega
      rw [this]

theorem wl_scale (c : Int) : ∀ (x : List Int) (s : Nat),
    wl (x.map (fun a => c * a)) s = (wl x s).map (fun a => (c * a.1, a.2))
  | [], s => rfl
  | a :: x, s => by simp only [List.map_cons, wl, wl_scale c x (s + 1)]

theorem wl_neg (x : List Int) (s : Nat) :
    wl (x.map (fun a => -a)) s = (wl x s).map (fun a => (-1 * a.1, a.2)) := by
  rw [← wl_scale]
  congr 1
  exact List.map_congr_left (fun a _ => by omega)

theorem wl_shift (c : Nat) : ∀ (x : List Int) (s : Nat),
    wl x (s + c) = (wl x s).map (fun a => (a.1, a.2 + c))
  | [], s => rfl
  | a :: x, s => by
      simp only [wl, List.map_cons]
      have : s + c + 1 = s + 1 + c := by omega
      rw [this, wl_shift c x (s + 1)]

theorem map_fst_wl : ∀ (x : List Int) (s : Nat), (wl x s).map Prod.fst = x
  | [], s => rfl
  | a :: x, s => by simp only [wl, List.map_cons, map_fst_wl x (s + 1)]

theorem length_wl : ∀ (x : List Int) (s : Nat), (wl x s).length = x.length
  | [], s => rfl
  | a :: x, s => by simp only [wl, List.length_cons, length_wl x (s + 1)]

theorem mem_wl : ∀ (x : List Int) (s : Nat) (a : Int × Nat), a ∈ wl x s →
    s ≤ a.2 ∧ a.2 < s + x.length
  | [], s, a, h => by simp [wl] at h
  | b :: x, s, a, h => by
      simp only [wl, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := mem_wl x (s + 1) a h
        simp only [List.length_cons]; omega

theorem mem_wl_pos : ∀ (x : List Int) (s i : Nat), s ≤ i → i < s + x.length →
    ∃ w : Int, (w, i) ∈ wl x s
  | [], s, i, h1, h2 => by simp at h2; omega
  | b :: x, s, i, h1, h2 => by
      by_cases hi : i = s
      · subst hi; exact ⟨b, by simp [wl]⟩
      · obtain ⟨w, hw⟩ := mem_wl_pos x (s + 1) i (by omega) (by simp at h2; omega)
        exact ⟨w, by simp [wl, hw]⟩

/-- The relation "the second position is `t` after the first". -/
def lag (t : Nat) (i i' : Nat) : Bool := decide (i' = i + t)

theorem ipG_lag_shift (t c : Nat) (x y : List Int) (s s' : Nat) :
    ipG (lag t) (wl x (s + c)) (wl y (s' + c)) = ipG (lag t) (wl x s) (wl y s') := by
  rw [wl_shift c x s, wl_shift c y s', ipG_key_left (lag t) (fun i => i + c),
    ipG_key_right (fun x y => lag t (x + c) y) (fun i => i + c)]
  apply ipG_congr
  intro a _ b _
  simp only [lag]
  by_cases h : b.2 = a.2 + t
  · have h' : b.2 + c = a.2 + c + t := by omega
    rw [decide_eq_true h, decide_eq_true h']
  · have h' : ¬ (b.2 + c = a.2 + c + t) := by omega
    rw [decide_eq_false h, decide_eq_false h']

/-- One step of the recursion for the weights. -/
def wstep (pq : List Int × List Int) : List Int × List Int :=
  (pq.1 ++ pq.2.map (fun x => ((4 ^ pq.1.length : Nat) : Int) * x),
   pq.1.map (fun x => ((4 ^ pq.1.length : Nat) : Int) * x) ++ pq.2.map (fun x => -x))

/-- The weights after `r` steps. -/
def weights : Nat → List Int × List Int
  | 0 => ([1], [2])
  | r + 1 => wstep (weights r)

example : weights 1 = ([1, 8], [4, -2]) := by decide
example : weights 2 = ([1, 8, 64, -32], [16, 128, -4, 2]) := by decide

theorem weights_length : ∀ r : Nat, (weights r).1.length = 2 ^ r ∧ (weights r).2.length = 2 ^ r
  | 0 => by simp [weights]
  | r + 1 => by
      have ih := weights_length r
      simp only [weights, wstep, List.length_append, List.length_map, ih.1, ih.2]
      rw [Nat.pow_succ]; omega

/-- (W2) The sum of the two autocorrelations vanishes at every lag `t ≥ 1`. -/
theorem weights_corr : ∀ (r t : Nat), 1 ≤ t →
    ipG (lag t) (wl (weights r).1 0) (wl (weights r).1 0)
      + ipG (lag t) (wl (weights r).2 0) (wl (weights r).2 0) = 0
  | 0, t, ht => by
      have h : ¬ (0 = t) := by omega
      simp [weights, wl, ipG, lsum, lag, h]
  | r + 1, t, ht => by
      have ih := weights_corr r t ht
      have hl := weights_length r
      simp only [weights, wstep]
      generalize weights r = pq at ih hl ⊢
      obtain ⟨p, q⟩ := pq
      simp only at ih hl ⊢
      generalize ((4 ^ p.length : Nat) : Int) = L
      rw [wl_append, wl_append, wl_scale, wl_scale, wl_neg, List.length_map]
      simp only [ipG_append_left, ipG_append_right, ipG_scale_left, ipG_scale_right]
      have hs : ipG (lag t) (wl q (0 + p.length)) (wl q (0 + p.length))
          = ipG (lag t) (wl q 0) (wl q 0) := ipG_lag_shift t p.length q q 0 0
      rw [hs]
      generalize ipG (lag t) (wl p 0) (wl p 0) = A at ih ⊢
      generalize ipG (lag t) (wl q 0) (wl q 0) = B at ih ⊢
      generalize ipG (lag t) (wl p 0) (wl q (0 + p.length)) = X
      generalize ipG (lag t) (wl q (0 + p.length)) (wl p 0) = Y
      have hB : B = -A := by omega
      subst hB
      grind

/-- `1, 2, 4, ..., 2^(n-1)`. -/
def pows (n : Nat) : List Nat := (List.range n).map (fun i => 2 ^ i)

theorem pows_add (a b : Nat) : pows (a + b) = pows a ++ (pows b).map (fun x => 2 ^ a * x) := by
  simp only [pows, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left (fun i _ => by simp [Nat.pow_add])

/-- (W1) The absolute values of the weights are the powers of two below `2^(2^(r+1))`. -/
theorem weights_abs : ∀ r : Nat,
    (((weights r).1 ++ (weights r).2).map Int.natAbs).Perm (pows (2 ^ (r + 1)))
  | 0 => List.Perm.of_eq (by decide)
  | r + 1 => by
      have ih := weights_abs r
      have hl := weights_length r
      simp only [weights, wstep]
      generalize weights r = pq at ih hl ⊢
      obtain ⟨p, q⟩ := pq
      simp only at ih hl ⊢
      have e1 : ∀ (x : List Int) (N : Nat), (x.map (fun a => (N : Int) * a)).map Int.natAbs
          = (x.map Int.natAbs).map (fun n => N * n) := by
        intro x N
        rw [List.map_map, List.map_map]
        exact List.map_congr_left (fun a _ => by simp [Int.natAbs_mul])
      have e2 : (q.map (fun a => -a)).map Int.natAbs = q.map Int.natAbs := by
        rw [List.map_map]
        exact List.map_congr_left (fun a _ => by simp)
      rw [List.map_append, List.map_append, List.map_append, e1, e1, e2]
      rw [List.map_append] at ih
      have hN : 4 ^ p.length = 2 ^ (2 ^ (r + 1)) := by
        rw [hl.1, Nat.pow_succ 2 r, Nat.mul_comm, Nat.pow_mul]
      have h2 : 2 ^ (r + 1 + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by
        rw [Nat.pow_succ 2 (r + 1)]; omega
      rw [h2, pows_add, hN]
      refine List.Perm.trans ?_ (List.Perm.append ih (ih.map _))
      rw [List.map_append, List.perm_iff_count]
      intro a
      simp only [List.count_append]
      omega

end OLH
