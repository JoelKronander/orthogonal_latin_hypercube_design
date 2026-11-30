import OLH_oa

/-!
# The direct product of two orthogonal Latin hypercubes

Let `L` be an orthogonal Latin hypercube with `n₁` runs and `k` columns and `M` one with `m` runs and
`k` columns, both in the integer scaling.  The design with the `n₁ m` rows `(i, l)`, `i < n₁`, `l < m`,
and the entries

    M l j + m * L i j

is an orthogonal Latin hypercube with `n₁ m` runs and `k` columns (`dprod_isOLH`).  So the largest
number of columns satisfies `k*(n₁ m) ≥ min (k*(n₁)) (k*(m))` (`exists_dprod`).  No matrix of signs is
needed, so the run sizes may be odd.

Core Lean 4 only, checked with Lean 4.36.0.  No `sorry`, no `native_decide`.
-/

namespace OLH

/-- Entry of the direct product in row `idx = i * m + l` and column `j`. -/
def dprodEntry (m : Nat) (L M : List (List Int)) (idx j : Nat) : Int :=
  (M.getD (idx % m) []).getD j 0 + (m : Int) * (L.getD (idx / m) []).getD j 0

/-- The direct product design. -/
def dprodOLH (n₁ m k : Nat) (L M : List (List Int)) : List (List Int) :=
  mkRows (n₁ * m) k (dprodEntry m L M)

theorem dprodEntry_block (m : Nat) (L M : List (List Int)) (i l j : Nat) (hl : l < m) :
    dprodEntry m L M (i * m + l) j
      = (M.getD l []).getD j 0 + (m : Int) * (L.getD i []).getD j 0 := by
  simp only [dprodEntry, digit_div hl, digit_mod hl]

/-- A sum of products of two shifted sequences. -/
theorem sumTo_shift_mul (t : Nat) (x y : Nat → Int) (c d : Int) :
    sumTo t (fun l => (x l + c) * (y l + d))
      = sumTo t (fun l => x l * y l) + d * sumTo t x + c * sumTo t y + (t : Int) * (c * d) := by
  induction t with
  | zero => simp [sumTo]
  | succ t ih =>
    simp only [sumTo]
    rw [ih]
    push_cast
    grind

/-- **The direct product of two orthogonal Latin hypercubes with the same number of columns.** -/
theorem dprod_isOLH {n₁ m k : Nat} {L M : List (List Int)}
    (hL : IsOLH n₁ k L) (hM : IsOLH m k M) :
    IsOLH (n₁ * m) k (dprodOLH n₁ m k L M) := by
  obtain ⟨hLlen, _, hLperm, hLorth⟩ := hL
  obtain ⟨hMlen, _, hMperm, hMorth⟩ := hM
  -- the columns of `L` and of `M` as functions of the row index
  have hLcol : ∀ j, col L j = (List.range n₁).map (fun i => (L.getD i []).getD j 0) := by
    intro j
    unfold col
    rw [map_eq_map_range (fun r : List Int => r.getD j 0) [] L, hLlen]
  have hMcol : ∀ j, col M j = (List.range m).map (fun l => (M.getD l []).getD j 0) := by
    intro j
    unfold col
    rw [map_eq_map_range (fun r : List Int => r.getD j 0) [] M, hMlen]
  have hcol : ∀ j, j < k → col (dprodOLH n₁ m k L M) j
      = (List.range n₁).flatMap (fun i => (List.range m).map (fun l : Nat =>
          (M.getD l []).getD j 0 + (m : Int) * (L.getD i []).getD j 0)) := by
    intro j hj
    unfold dprodOLH
    rw [col_mkRows _ _ _ _ hj, map_range_mul]
    have : ∀ i : Nat, (List.range m).map (fun l : Nat => dprodEntry m L M (i * m + l) j)
        = (List.range m).map (fun l : Nat =>
          (M.getD l []).getD j 0 + (m : Int) * (L.getD i []).getD j 0) := by
      intro i
      apply List.map_congr_left
      intro l hl
      exact dprodEntry_block m L M i l j (List.mem_range.mp hl)
    simp only [this]
  -- every column of `M` sums to zero
  have hMsum : ∀ j, j < k → sumTo m (fun l => (M.getD l []).getD j 0) = 0 := by
    intro j hj
    rw [← rsum_map_range, ← hMcol j, rsum_perm (hMperm j hj)]
    unfold levels
    rw [rsum_map_range]
    exact sumTo_beta m
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dprodOLH, mkRows]
  · intro r hr
    simp only [dprodOLH, mkRows, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · intro j hj
    rw [hcol j hj]
    -- a block is a rearrangement of the shifted levels of an `m`-run design
    have hblock : ∀ c : Int, ((List.range m).map (fun l : Nat => (M.getD l []).getD j 0 + c)).Perm
        ((List.range m).map (fun l : Nat => (2 * (l : Int) - ((m : Int) - 1)) + c)) := by
      intro c
      have h := (hMperm j hj).map (fun x : Int => x + c)
      rw [hMcol j] at h
      simp only [levels, List.map_map] at h
      exact h
    have h1 := perm_flatMap_pointwise
      (fun i => (List.range m).map (fun l : Nat =>
          (M.getD l []).getD j 0 + (m : Int) * (L.getD i []).getD j 0))
      (fun i => (List.range m).map (fun l : Nat =>
          (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (L.getD i []).getD j 0))
      (List.range n₁)
      (fun i _ => hblock _)
    have h2 : (List.range n₁).flatMap (fun i => (List.range m).map (fun l : Nat =>
          (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (L.getD i []).getD j 0))
        = (col L j).flatMap (fun lam => (List.range m).map
            (fun l : Nat => (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * lam)) := by
      rw [hLcol j, List.flatMap_map]
    have h3 := List.Perm.flatMap_right (fun lam : Int => (List.range m).map
        (fun l : Nat => (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * lam)) (hLperm j hj)
    rw [levels_mul] at h3
    exact h1.trans (h2 ▸ h3)
  · intro j₁ hj₁ j₂ hj₂ hne
    unfold dprodOLH
    rw [col_mkRows _ _ _ _ hj₁, col_mkRows _ _ _ _ hj₂, dot_map_range, sumTo_mul]
    have hMdot : sumTo m (fun l => (M.getD l []).getD j₁ 0 * (M.getD l []).getD j₂ 0) = 0 := by
      rw [← dot_map_range, ← hMcol j₁, ← hMcol j₂]
      exact hMorth j₁ hj₁ j₂ hj₂ hne
    have hLdot : sumTo n₁ (fun i => (L.getD i []).getD j₁ 0 * (L.getD i []).getD j₂ 0) = 0 := by
      rw [← dot_map_range, ← hLcol j₁, ← hLcol j₂]
      exact hLorth j₁ hj₁ j₂ hj₂ hne
    have hblock : ∀ i, i < n₁ →
        sumTo m (fun l : Nat => dprodEntry m L M (i * m + l) j₁ * dprodEntry m L M (i * m + l) j₂)
          = ((m : Int) * (m : Int) * (m : Int)) * ((L.getD i []).getD j₁ 0 * (L.getD i []).getD j₂ 0) := by
      intro i _
      rw [sumTo_congr (fun l hl => by
        rw [dprodEntry_block m L M i l j₁ hl, dprodEntry_block m L M i l j₂ hl])]
      rw [sumTo_shift_mul, hMdot, hMsum j₁ hj₁, hMsum j₂ hj₂]
      grind
    rw [sumTo_congr hblock, sumTo_const_mul, hLdot]
    simp

/-- The direct product, as an existence statement: `k*(n₁ m) ≥ min (k*(n₁)) (k*(m))`. -/
theorem exists_dprod {n₁ m k : Nat} (h₁ : ∃ L : List (List Int), IsOLH n₁ k L)
    (h₂ : ∃ M : List (List Int), IsOLH m k M) :
    ∃ D : List (List Int), IsOLH (n₁ * m) k D := by
  obtain ⟨L, hL⟩ := h₁
  obtain ⟨M, hM⟩ := h₂
  exact ⟨dprodOLH n₁ m k L M, dprod_isOLH hL hM⟩

end OLH

#print axioms OLH.dprod_isOLH
