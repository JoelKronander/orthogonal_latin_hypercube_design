import OLH

/-!
# Sums and inner products of lists

`lsum` is the sum of a list of integers.  The lemmas here are about `lsum`, about the inner product
`dot`, and about the sum and the squared length of the levels: `3 · (levels · levels) = n(n² − 1)`.
Core Lean only.
-/

namespace OLH

/-- Sum of a list of integers. -/
def lsum : List Int → Int
  | [] => 0
  | a :: l => a + lsum l

theorem lsum_map_add {α : Type} (l : List α) (f g : α → Int) :
    lsum (l.map (fun s => f s + g s)) = lsum (l.map f) + lsum (l.map g) := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => simp only [List.map_cons, lsum, ih]; omega

theorem lsum_map_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    lsum (l.map (fun s => c * f s)) = c * lsum (l.map f) := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => simp only [List.map_cons, lsum, ih, Int.mul_add]

theorem lsum_map_const {α : Type} (l : List α) (c : Int) :
    lsum (l.map (fun _ => c)) = (l.length : Int) * c := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => simp only [List.map_cons, lsum, ih, List.length_cons]; grind

theorem lsum_map_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ s ∈ l, f s = g s) :
    lsum (l.map f) = lsum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, lsum]
    rw [h a (List.mem_cons_self ..), ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

theorem lsum_map_nonneg {α : Type} (l : List α) (f : α → Int) (h0 : ∀ s ∈ l, 0 ≤ f s) :
    0 ≤ lsum (l.map f) := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih =>
    simp only [List.map_cons, lsum]
    have h1 := h0 a (List.mem_cons_self ..)
    have h2 := ih (fun s hs => h0 s (List.mem_cons_of_mem _ hs))
    omega

theorem le_lsum_of_mem {α : Type} (l : List α) (f : α → Int) (h0 : ∀ s ∈ l, 0 ≤ f s)
    (r : α) (hr : r ∈ l) : f r ≤ lsum (l.map f) := by
  induction l with
  | nil => cases hr
  | cons a l ih =>
    simp only [List.map_cons, lsum]
    have h1 := h0 a (List.mem_cons_self ..)
    have h2 := lsum_map_nonneg l f (fun s hs => h0 s (List.mem_cons_of_mem _ hs))
    rcases List.mem_cons.mp hr with rfl | hr'
    · omega
    · have := ih (fun s hs => h0 s (List.mem_cons_of_mem _ hs)) hr'
      omega

theorem lsum_eq_zero {α : Type} (l : List α) (f : α → Int) (h0 : ∀ s ∈ l, 0 ≤ f s)
    (hs : lsum (l.map f) = 0) : ∀ s ∈ l, f s = 0 := by
  intro s hsl
  have h1 := le_lsum_of_mem l f h0 s hsl
  have h2 := h0 s hsl
  omega

theorem dot_nil_left (l : List Int) : dot [] l = 0 := by cases l <;> rfl
theorem dot_nil_right (l : List Int) : dot l [] = 0 := by cases l <;> rfl

theorem dot_map {α : Type} (l : List α) (f g : α → Int) :
    dot (l.map f) (l.map g) = lsum (l.map (fun a => f a * g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, dot, lsum, ih]

theorem mul_self_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    simpa [Int.neg_mul_neg] using this

theorem dot_self_nonneg (l : List Int) : 0 ≤ dot l l := by
  induction l with
  | nil => simp [dot]
  | cons a l ih =>
    simp only [dot]
    have := mul_self_nonneg' a
    omega

theorem dot_cons_drop (b : Int) (q s : List Int) (j : Nat) :
    dot (b :: q) (s.drop j) = b * s.getD j 0 + dot q (s.drop (j + 1)) := by
  by_cases h : j < s.length
  · rw [List.drop_eq_getElem_cons h]
    simp [dot, List.getD_eq_getElem?_getD, h]
  · have h' : s.length ≤ j := by omega
    rw [List.drop_eq_nil_of_le h', List.drop_eq_nil_of_le (by omega)]
    simp [dot_nil_right, List.getD_eq_getElem?_getD, List.getElem?_eq_none h']

/-- Weighted sums of inner products vanish when the weights are orthogonal to every column used. -/
theorem cross_zero (rows : List (List Int)) (u : List Int → Int) :
    ∀ (q : List Int) (j : Nat),
      (∀ c, c < q.length → lsum (rows.map (fun s => u s * s.getD (j + c) 0)) = 0) →
      lsum (rows.map (fun s => u s * dot q (s.drop j))) = 0
  | [], j, _ => by
      rw [lsum_map_congr rows _ (fun _ => 0) (fun s _ => by simp [dot_nil_left]), lsum_map_const]
      simp
  | b :: q, j, h => by
      have ih := cross_zero rows u q (j + 1) (fun c hc => by
        have := h (c + 1) (by simp; omega)
        have e : j + (c + 1) = j + 1 + c := by omega
        rw [e] at this; exact this)
      have e : ∀ s ∈ rows, u s * dot (b :: q) (s.drop j)
          = b * (u s * s.getD j 0) + u s * dot q (s.drop (j + 1)) := by
        intro s _
        rw [dot_cons_drop]; grind
      have h0 := h 0 (by simp)
      simp only [Nat.add_zero] at h0
      rw [lsum_map_congr rows _ _ e, lsum_map_add, lsum_map_mul_left, h0, ih]
      simp

/-- If the columns are mutually orthogonal with squared length `S`, then
`sum over rows s of (q . s)^2 = S (q . q)`. -/
theorem frame (rows : List (List Int)) (S : Int) :
    ∀ (q : List Int) (j : Nat),
      (∀ c c', c < q.length → c' < q.length →
          lsum (rows.map (fun s => s.getD (j + c) 0 * s.getD (j + c') 0)) = if c = c' then S else 0) →
      lsum (rows.map (fun s => dot q (s.drop j) * dot q (s.drop j))) = S * dot q q
  | [], j, _ => by
      rw [lsum_map_congr rows _ (fun _ => 0) (fun s _ => by simp [dot_nil_left]), lsum_map_const]
      simp [dot]
  | b :: q, j, h => by
      have ih := frame rows S q (j + 1) (fun c c' hc hc' => by
        have := h (c + 1) (c' + 1) (by simp; omega) (by simp; omega)
        have e : j + (c + 1) = j + 1 + c := by omega
        have e' : j + (c' + 1) = j + 1 + c' := by omega
        rw [e, e'] at this
        by_cases hcc : c = c'
        · subst hcc; simpa using this
        · have hne : c + 1 ≠ c' + 1 := by omega
          simpa [hcc, hne] using this)
      have hx := cross_zero rows (fun s => s.getD j 0) q (j + 1) (fun c hc => by
        have := h 0 (c + 1) (by simp) (by simp; omega)
        have e : j + (c + 1) = j + 1 + c := by omega
        have hne : (0 : Nat) ≠ c + 1 := by omega
        rw [e] at this
        simpa [hne] using this)
      have hd := h 0 0 (by simp) (by simp)
      simp only [Nat.add_zero, ite_true] at hd
      have e : ∀ s ∈ rows, dot (b :: q) (s.drop j) * dot (b :: q) (s.drop j)
          = (b * b * (s.getD j 0 * s.getD j 0) + (2 * b) * (s.getD j 0 * dot q (s.drop (j + 1))))
            + dot q (s.drop (j + 1)) * dot q (s.drop (j + 1)) := by
        intro s _
        rw [dot_cons_drop]; grind
      rw [lsum_map_congr rows _ _ e, lsum_map_add, lsum_map_add, lsum_map_mul_left, lsum_map_mul_left,
        hd, hx, ih]
      simp only [dot]
      grind

/-- Sum over the rows of their squared lengths: (number of columns) times `S`. -/
theorem trace_sum (rows : List (List Int)) (S : Int) (k : Nat) (hrow : ∀ r ∈ rows, r.length = k)
    (hdiag : ∀ c, c < k → lsum (rows.map (fun s => s.getD c 0 * s.getD c 0)) = S) :
    ∀ (d j : Nat), j + d = k →
      lsum (rows.map (fun s => dot (s.drop j) (s.drop j))) = (d : Int) * S
  | 0, j, hj => by
      rw [lsum_map_congr rows _ (fun _ => 0) (fun s hs => by
        rw [List.drop_eq_nil_of_le (by have := hrow s hs; omega)]; rfl), lsum_map_const]
      simp
  | d + 1, j, hj => by
      have ih := trace_sum rows S k hrow hdiag d (j + 1) (by omega)
      have e : ∀ s ∈ rows, dot (s.drop j) (s.drop j)
          = s.getD j 0 * s.getD j 0 + dot (s.drop (j + 1)) (s.drop (j + 1)) := by
        intro s hs
        have hl : j < s.length := by have := hrow s hs; omega
        rw [List.drop_eq_getElem_cons hl]
        simp [dot, List.getD_eq_getElem?_getD, hl]
      rw [lsum_map_congr rows _ _ e, lsum_map_add, hdiag j (by omega), ih]
      grind

theorem lsum_append (l₁ l₂ : List Int) : lsum (l₁ ++ l₂) = lsum l₁ + lsum l₂ := by
  induction l₁ with
  | nil => simp [lsum]
  | cons a l ih => simp only [List.cons_append, lsum, ih]; omega

theorem lsum_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) : lsum l₁ = lsum l₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [lsum, ih]
  | swap a b l => simp only [lsum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem dot_self_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) : dot l₁ l₁ = dot l₂ l₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [dot, ih]
  | swap a b l => simp only [dot]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Sum of the numbers `2 i - a`, `i < m`. -/
theorem lsum_range_levels (a : Int) : ∀ m : Nat,
    lsum ((List.range m).map (fun (i : Nat) => 2 * (i : Int) - a))
      = (m : Int) * ((m : Int) - 1) - a * (m : Int)
  | 0 => by simp [lsum]
  | m + 1 => by
      rw [List.range_succ, List.map_append, lsum_append, lsum_range_levels a m]
      simp only [List.map_cons, List.map_nil, lsum]
      have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by simp
      rw [this]; grind

/-- Three times the sum of the squares of the numbers `2 i - a`, `i < m`. -/
theorem dot_range_levels (a : Int) : ∀ m : Nat,
    3 * dot ((List.range m).map (fun (i : Nat) => 2 * (i : Int) - a))
            ((List.range m).map (fun (i : Nat) => 2 * (i : Int) - a))
      = 2 * ((m : Int) - 1) * m * (2 * m - 1) - 6 * a * m * ((m : Int) - 1) + 3 * m * a * a
  | 0 => by simp [dot]
  | m + 1 => by
      rw [List.range_succ, List.map_append, dot_append _ _ _ _ rfl, Int.mul_add, dot_range_levels a m]
      simp only [List.map_cons, List.map_nil, dot]
      have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by simp
      rw [this]; grind

theorem lsum_levels (n : Nat) : lsum (levels n) = 0 := by
  unfold levels; rw [lsum_range_levels]; grind

/-- The squared length of a column in the integer scaling: `3 S = n (n^2 - 1)`. -/
theorem dot_levels (n : Nat) : 3 * dot (levels n) (levels n) = (n : Int) * ((n : Int) * n - 1) := by
  unfold levels; rw [dot_range_levels]; grind

end OLH
