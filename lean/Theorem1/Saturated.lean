import OLH.Lists

/-!
# No design with `n − 1` columns when 4 or 3 divides `n`

* `no_saturated_of_four_dvd`: if 4 divides `n`, no orthogonal Latin hypercube with `n` runs has `n − 1`
  columns.  With `n − 1` columns, the columns and the all-ones vector form an orthogonal basis, so
  every run has squared length `(n − 1)(n² − 1)/3`; a sum of `n − 1` odd squares is `n − 1` modulo 8.
  This is the first step of the proof of Theorem 1 (a).
* `no_saturated_of_three_dvd`: the same when 3 divides `n`, used for Theorem 1 (b).

Core Lean only.
-/

namespace OLH

/-- **Row identity.** In a design with `n` runs and `n - 1` columns, every run `r` satisfies
`n (r . r) = (n - 1) S`, where `S` is the squared length of a column. -/
theorem row_norm_of_saturated (n k : Nat) (rows : List (List Int)) (h : IsOLH n k rows)
    (hk : k + 1 = n) (hn : 2 ≤ n) :
    ∀ r ∈ rows, (n : Int) * dot r r = ((n : Int) - 1) * dot (levels n) (levels n) := by
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  generalize hS : dot (levels n) (levels n) = S
  have hS0 : 0 ≤ S := by rw [← hS]; exact dot_self_nonneg _
  have colsum : ∀ c, c < k → lsum (rows.map (fun s => s.getD c 0)) = 0 := by
    intro c hc
    have := lsum_perm (hperm c hc)
    rw [lsum_levels] at this
    exact this
  have gram : ∀ i j, i < k → j < k →
      lsum (rows.map (fun s => s.getD i 0 * s.getD j 0)) = if i = j then S else 0 := by
    intro i j hi hj
    have e : lsum (rows.map (fun s => s.getD i 0 * s.getD j 0)) = dot (col rows i) (col rows j) := by
      unfold col; rw [dot_map]
    rw [e]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; rw [dot_self_perm (hperm i hi), hS]
    · simp only [hij, ite_false]; exact horth i hi j hj hij
  have tr : lsum (rows.map (fun s => dot s s)) = (k : Int) * S := by
    have := trace_sum rows S k hrow (fun c hc => by simpa using gram c c hc hc) k 0 (by omega)
    simpa using this
  obtain ⟨a, ha⟩ : ∃ a : Int, a = (n : Int) - 1 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by omega
  have key : ∀ r ∈ rows, 0 ≤ a * S - (n : Int) * dot r r := by
    intro r hr
    have hrl := hrow r hr
    have I1 : lsum (rows.map (fun s => dot r s)) = 0 := by
      have := cross_zero rows (fun _ => 1) r 0 (fun c hc => by
        simpa using colsum c (by omega))
      simpa using this
    have I2 : lsum (rows.map (fun s => dot r s * dot r s)) = S * dot r r := by
      have := frame rows S r 0 (fun c c' hc hc' => by simpa using gram c c' (by omega) (by omega))
      simpa using this
    have hg0 : 0 ≤ dot r r := dot_self_nonneg r
    have hsum : lsum (rows.map (fun s => (a * dot r s + dot r r) * (a * dot r s + dot r r)))
        = a * a * (S * dot r r) + (n : Int) * (dot r r * dot r r) := by
      have e : ∀ s ∈ rows, (a * dot r s + dot r r) * (a * dot r s + dot r r)
          = (a * a * (dot r s * dot r s) + (2 * a * dot r r) * dot r s) + dot r r * dot r r := by
        intro s _; grind
      rw [lsum_map_congr rows _ _ e, lsum_map_add, lsum_map_add, lsum_map_mul_left, lsum_map_mul_left,
        lsum_map_const, I1, I2, hlen]
      grind
    have hle := le_lsum_of_mem rows (fun s => (a * dot r s + dot r r) * (a * dot r s + dot r r))
      (fun s _ => mul_self_nonneg' _) r hr
    rw [hsum] at hle
    try simp only at hle
    have hfac : a * a * (S * dot r r) + (n : Int) * (dot r r * dot r r)
        - (a * dot r r + dot r r) * (a * dot r r + dot r r)
        = dot r r * (a * (a * S - (n : Int) * dot r r)) := by grind
    have hprod : 0 ≤ dot r r * (a * (a * S - (n : Int) * dot r r)) := by omega
    by_cases hgz : dot r r = 0
    · rw [hgz]
      have := Int.mul_nonneg (by omega : (0 : Int) ≤ a) hS0
      simpa using this
    · have hgpos : 0 < dot r r := by omega
      apply Int.not_lt.mp
      intro hneg
      have h1 : a * (a * S - (n : Int) * dot r r) < 0 := Int.mul_neg_of_pos_of_neg (by omega) hneg
      have h2 : dot r r * (a * (a * S - (n : Int) * dot r r)) < 0 := Int.mul_neg_of_pos_of_neg hgpos h1
      omega
  have total : lsum (rows.map (fun r => a * S - (n : Int) * dot r r)) = 0 := by
    have e : ∀ r ∈ rows, a * S - (n : Int) * dot r r = a * S + (-(n : Int)) * dot r r := by
      intro r _; grind
    rw [lsum_map_congr rows _ _ e, lsum_map_add, lsum_map_const, lsum_map_mul_left, tr, hlen]
    have : (n : Int) = (k : Int) + 1 := by omega
    grind
  intro r hr
  have := lsum_eq_zero rows (fun r => a * S - (n : Int) * dot r r) key total r hr
  try simp only at this
  rw [← ha]; omega

theorem sq_mod8_of_odd (a : Int) (h : a % 2 = 1) : a * a % 8 = 1 := by
  have h8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rw [Int.mul_emod]
  rcases h8 with h | h | h | h <;> rw [h] <;> decide

theorem dot_self_mod8 (l : List Int) (h : ∀ a ∈ l, a % 2 = 1) :
    dot l l % 8 = (l.length : Int) % 8 := by
  induction l with
  | nil => simp [dot]
  | cons a l ih =>
    have h1 := sq_mod8_of_odd a (h a (List.mem_cons_self ..))
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [dot, List.length_cons]
    have : ((l.length + 1 : Nat) : Int) = (l.length : Int) + 1 := by simp
    rw [this]; omega

/-- **No design with `n - 1` columns when `n` is divisible by 4.** -/
theorem no_saturated_of_four_dvd (n : Nat) (hn : 0 < n) (h4 : n % 4 = 0) (rows : List (List Int)) :
    ¬ IsOLH n (n - 1) rows := by
  intro h
  have hid := row_norm_of_saturated n (n - 1) rows h (by omega) (by omega)
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  obtain ⟨r, hr⟩ : ∃ r, r ∈ rows := by
    cases rows with
    | nil => simp at hlen; omega
    | cons r _ => exact ⟨r, List.mem_cons_self ..⟩
  have hrl := hrow r hr
  have hodd : ∀ a ∈ r, a % 2 = 1 := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
    have hck : c < n - 1 := by omega
    have hmem : r[c] ∈ col rows c := by
      unfold col
      exact List.mem_map.mpr ⟨r, hr, by simp [List.getD_eq_getElem?_getD, hc]⟩
    have hl := (hperm c hck).mem_iff.mp hmem
    unfold levels at hl
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hl
    omega
  have hmod := dot_self_mod8 r hodd
  have h3 := dot_levels n
  have hg := hid r hr
  obtain ⟨t, ht⟩ : ∃ t : Nat, n = 4 * t := ⟨n / 4, by omega⟩
  have hnI : (n : Int) = 4 * (t : Int) := by omega
  have hlI : (r.length : Int) = 4 * (t : Int) - 1 := by omega
  rw [hlI] at hmod
  rw [hnI] at hg h3
  generalize dot r r = g at hg hmod
  generalize dot (levels n) (levels n) = S at hg h3
  have ht0 : (0 : Int) < (t : Int) := by omega
  -- 3 * (4t * g) = (4t - 1) * (3 S) = (4t - 1) * (4t * (16 t^2 - 1))
  have e1 : 4 * (t : Int) * (3 * g) = 4 * (t : Int) * ((4 * (t : Int) - 1) * (4 * (t : Int) * (4 * (t : Int)) - 1)) := by
    grind
  have e2 : 3 * g = (4 * (t : Int) - 1) * (4 * (t : Int) * (4 * (t : Int)) - 1) :=
    Int.eq_of_mul_eq_mul_left (by omega) e1
  have e3 : 3 * g = 64 * ((t : Int) * t * t) - 16 * ((t : Int) * t) - 4 * (t : Int) + 1 := by
    rw [e2]; grind
  generalize (t : Int) * t * t = w at e3
  generalize (t : Int) * t = u at e3
  omega

theorem lsum_eq_single {α : Type} (f : α → Int) (r : α) :
    ∀ (l : List α), (∀ s ∈ l, 0 ≤ f s) → r ∈ l → lsum (l.map f) = f r → ∀ s ∈ l, s ≠ r → f s = 0
  | [], _, hr, _ => by cases hr
  | b :: l, h0, hr, hs => by
      simp only [List.map_cons, lsum] at hs
      have h0b := h0 b (List.mem_cons_self ..)
      have h0l : ∀ s ∈ l, 0 ≤ f s := fun s hs => h0 s (List.mem_cons_of_mem _ hs)
      have hl0 := lsum_map_nonneg l f h0l
      intro s hsm hne
      rcases List.mem_cons.mp hr with hrb | hrl
      · -- r = b
        subst hrb
        have hz : lsum (l.map f) = 0 := by omega
        rcases List.mem_cons.mp hsm with hsb | hsl
        · exact absurd hsb hne
        · exact lsum_eq_zero l f h0l hz s hsl
      · have hle := le_lsum_of_mem l f h0l r hrl
        have hb0 : f b = 0 := by omega
        rcases List.mem_cons.mp hsm with hsb | hsl
        · rw [hsb]; exact hb0
        · exact lsum_eq_single f r l h0l hrl (by omega) s hsl hne

/-- **Second row identity.** In a design with `n` runs and `n - 1` columns, two different runs
`r`, `s` satisfy `n (r . s) = -S`. -/
theorem row_cross_of_saturated (n k : Nat) (rows : List (List Int)) (h : IsOLH n k rows)
    (hk : k + 1 = n) (hn : 2 ≤ n) :
    ∀ r ∈ rows, ∀ s ∈ rows, s ≠ r →
      (n : Int) * dot r s = - dot (levels n) (levels n) := by
  have hid := row_norm_of_saturated n k rows h hk hn
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  generalize hS : dot (levels n) (levels n) = S at hid
  have colsum : ∀ c, c < k → lsum (rows.map (fun s => s.getD c 0)) = 0 := by
    intro c hc
    have := lsum_perm (hperm c hc)
    rw [lsum_levels] at this
    exact this
  have gram : ∀ i j, i < k → j < k →
      lsum (rows.map (fun s => s.getD i 0 * s.getD j 0)) = if i = j then S else 0 := by
    intro i j hi hj
    have e : lsum (rows.map (fun s => s.getD i 0 * s.getD j 0)) = dot (col rows i) (col rows j) := by
      unfold col; rw [dot_map]
    rw [e]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; rw [dot_self_perm (hperm i hi), hS]
    · simp only [hij, ite_false]; exact horth i hi j hj hij
  obtain ⟨a, ha⟩ : ∃ a : Int, a = (n : Int) - 1 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by omega
  intro r hr s hs hne
  have hrl := hrow r hr
  have hg := hid r hr
  rw [← ha] at hg
  have I1 : lsum (rows.map (fun s => dot r s)) = 0 := by
    have := cross_zero rows (fun _ => 1) r 0 (fun c hc => by
      simpa using colsum c (by omega))
    simpa using this
  have I2 : lsum (rows.map (fun s => dot r s * dot r s)) = S * dot r r := by
    have := frame rows S r 0 (fun c c' hc hc' => by simpa using gram c c' (by omega) (by omega))
    simpa using this
  have hsum : lsum (rows.map (fun s => (a * dot r s + dot r r) * (a * dot r s + dot r r)))
      = (a * dot r r + dot r r) * (a * dot r r + dot r r) := by
    have e : ∀ s ∈ rows, (a * dot r s + dot r r) * (a * dot r s + dot r r)
        = (a * a * (dot r s * dot r s) + (2 * a * dot r r) * dot r s) + dot r r * dot r r := by
      intro s _; grind
    rw [lsum_map_congr rows _ _ e, lsum_map_add, lsum_map_add, lsum_map_mul_left, lsum_map_mul_left,
      lsum_map_const, I1, I2, hlen]
    have hfac : a * a * (S * dot r r) + (n : Int) * (dot r r * dot r r)
        - (a * dot r r + dot r r) * (a * dot r r + dot r r)
        = dot r r * (a * (a * S - (n : Int) * dot r r)) := by grind
    have hz : a * S - (n : Int) * dot r r = 0 := by omega
    rw [hz] at hfac
    simp only [Int.mul_zero] at hfac
    grind
  have hzero := lsum_eq_single (fun s => (a * dot r s + dot r r) * (a * dot r s + dot r r)) r rows
    (fun s _ => mul_self_nonneg' _) hr hsum s hs hne
  try simp only at hzero
  have hlin : a * dot r s + dot r r = 0 := by
    rcases Int.mul_eq_zero.mp hzero with h | h <;> exact h
  -- n * (a * D) = - n * g = - a * S, so a * (n * D + S) = 0
  have hmul : a * ((n : Int) * dot r s + S) = 0 := by grind
  rcases Int.mul_eq_zero.mp hmul with h | h
  · omega
  · omega

/-- **No design with `n - 1` columns when `n` is divisible by 3.** -/
theorem no_saturated_of_three_dvd (n : Nat) (hn : 2 ≤ n) (h3 : n % 3 = 0) (rows : List (List Int)) :
    ¬ IsOLH n (n - 1) rows := by
  intro h
  have hcross := row_cross_of_saturated n (n - 1) rows h (by omega) hn
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  have h3S := dot_levels n
  obtain ⟨t, ht⟩ : ∃ t : Nat, n = 3 * t := ⟨n / 3, by omega⟩
  have hnI : (n : Int) = 3 * (t : Int) := by omega
  have ht0 : (0 : Int) < (t : Int) := by omega
  obtain ⟨r, hr⟩ : ∃ r, r ∈ rows := by
    cases rows with
    | nil => simp at hlen; omega
    | cons r _ => exact ⟨r, List.mem_cons_self ..⟩
  by_cases hall : ∀ s ∈ rows, s = r
  · -- all runs equal: the first column would be constant, which is impossible
    have c0 : lsum (rows.map (fun s => s.getD 0 0)) = 0 := by
      have := lsum_perm (hperm 0 (by omega))
      rw [lsum_levels] at this
      exact this
    have g0 : lsum (rows.map (fun s => s.getD 0 0 * s.getD 0 0)) = dot (levels n) (levels n) := by
      have e : lsum (rows.map (fun s => s.getD 0 0 * s.getD 0 0)) = dot (col rows 0) (col rows 0) := by
        unfold col; rw [dot_map]
      rw [e, dot_self_perm (hperm 0 (by omega))]
    rw [lsum_map_congr rows _ (fun _ => r.getD 0 0) (fun s hs => by rw [hall s hs]), lsum_map_const,
      hlen] at c0
    rw [lsum_map_congr rows _ (fun _ => r.getD 0 0 * r.getD 0 0) (fun s hs => by rw [hall s hs]),
      lsum_map_const, hlen] at g0
    have hr0 : r.getD 0 0 = 0 := by
      rcases Int.mul_eq_zero.mp c0 with h | h
      · omega
      · exact h
    rw [hr0] at g0
    simp only [Int.mul_zero] at g0
    rw [← g0, hnI] at h3S
    -- 0 = 3 t (9 t^2 - 1), impossible for t > 0
    have hpos : 0 < (3 * (t : Int)) * (3 * (t : Int) * (3 * (t : Int)) - 1) := by
      apply Int.mul_pos (by omega)
      have : 0 < (t : Int) * (t : Int) := Int.mul_pos ht0 ht0
      have e : 3 * (t : Int) * (3 * (t : Int)) = 9 * ((t : Int) * (t : Int)) := by grind
      rw [e]; omega
    omega
  · have hex : ∃ s, s ∈ rows ∧ s ≠ r := by
      apply Classical.byContradiction
      intro hno
      apply hall
      intro s hs
      apply Classical.byContradiction
      intro hne
      exact hno ⟨s, hs, hne⟩
    obtain ⟨s, hs, hne⟩ := hex
    have hc := hcross r hr s hs hne
    generalize dot r s = D at hc
    generalize dot (levels n) (levels n) = S at hc h3S
    rw [hnI] at hc h3S
    -- 3 t * (3 D) = -(3 S) = -(3 t (9 t^2 - 1))
    have e1 : 3 * (t : Int) * (3 * D) = 3 * (t : Int) * (-(3 * (t : Int) * (3 * (t : Int)) - 1)) := by
      grind
    have e2 : 3 * D = -(3 * (t : Int) * (3 * (t : Int)) - 1) :=
      Int.eq_of_mul_eq_mul_left (by omega) e1
    have e3 : 3 * D = -(9 * ((t : Int) * (t : Int)) - 1) := by rw [e2]; grind
    generalize (t : Int) * (t : Int) = u at e3
    omega

/-! ## Not vacuous

With 2 runs there is a design with `n - 1 = 1` column, so designs with `n - 1` columns are not
excluded by the definition itself, and the two run identities can be seen to hold on it. -/

example : IsOLH 2 1 [[-1], [1]] := by unfold IsOLH; decide +kernel
example : (2 : Int) * dot [-1] [-1] = ((2 : Int) - 1) * dot (levels 2) (levels 2) := by decide +kernel
example : (2 : Int) * dot [-1] [1] = - dot (levels 2) (levels 2) := by decide +kernel

end OLH
