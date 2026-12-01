/-!
# Orthogonal Latin hypercubes: the definition

A design is a list of rows of integers, in the integer scaling of Section 2 of the paper: every entry
is twice the centred level, so a column of a design with `n` runs is a rearrangement of
`-(n-1), -(n-3), …, n-3, n-1`.

* `IsOLH n k D`: `D` is an orthogonal Latin hypercube with `n` runs and `k` columns.
* `HasOLH n k`: such a design exists, `k*(n) ≥ k`.
* `ColsLe n k`: no design with `n` runs has more than `k` columns, `k*(n) ≤ k`.
* `KStar n k`: both, `k*(n) = k`.

Core Lean only.
-/

namespace OLH

/-- Column `j` of a design given as a list of rows. -/
def col (rows : List (List Int)) (j : Nat) : List Int :=
  rows.map (fun r => r.getD j 0)

/-- Inner product of two integer lists. -/
def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- Twice the centred levels of an `n`-run Latin hypercube: `2 i - (n - 1)` for `i = 0, ..., n-1`. -/
def levels (n : Nat) : List Int :=
  (List.range n).map (fun (i : Nat) => 2 * (i : Int) - ((n : Int) - 1))

/-- Orthogonal Latin hypercube with `n` runs and `k` columns, as a proposition. -/
def IsOLH (n k : Nat) (rows : List (List Int)) : Prop :=
  rows.length = n
  ∧ (∀ r ∈ rows, r.length = k)
  ∧ (∀ j, j < k → (col rows j).Perm (levels n))
  ∧ (∀ i, i < k → ∀ j, j < k → i ≠ j → dot (col rows i) (col rows j) = 0)

/-- The levels written out, as a sanity check on the definition. -/
example : levels 12 = [-11, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9, 11] := by decide +kernel
example : levels 13 = [-12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12] := by decide +kernel

/-! ## How the theorems are stated -/

/-- An orthogonal Latin hypercube with `n` runs and `k` columns exists: `k*(n) ≥ k`. -/
def HasOLH (n k : Nat) : Prop := ∃ D : List (List Int), IsOLH n k D

/-- No orthogonal Latin hypercube with `n` runs has more than `k` columns: `k*(n) ≤ k`. -/
def ColsLe (n k : Nat) : Prop := ∀ (j : Nat) (D : List (List Int)), IsOLH n j D → j ≤ k

/-- The largest number of columns for `n` runs is `k`: `k*(n) = k`. -/
def KStar (n k : Nat) : Prop := HasOLH n k ∧ ColsLe n k

/-! ## Rows appended, columns dropped -/

theorem col_append (a b : List (List Int)) (j : Nat) : col (a ++ b) j = col a j ++ col b j := by
  simp [col]

theorem dot_append : ∀ (a c b d : List Int), a.length = c.length →
    dot (a ++ b) (c ++ d) = dot a c + dot b d
  | [], [], b, d, _ => by simp [dot]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: as, y :: cs, b, d, h => by
      have ih := dot_append as cs b d (by simpa using h)
      simp [dot, ih, Int.add_assoc]

/-- Keeping the first `k` entries of every row does not change column `j < k`. -/
theorem col_map_take (rows : List (List Int)) (k j : Nat) (hj : j < k) :
    col (rows.map (List.take k)) j = col rows j := by
  simp only [col, List.map_map]
  apply List.map_congr_left
  intro r _
  simp [List.getD_eq_getElem?_getD, hj]

/-- Keeping the first `j` columns of a design keeps it an orthogonal Latin hypercube. -/
theorem isOLH_take (n k j : Nat) (hjk : j ≤ k) (rows : List (List Int)) (h : IsOLH n k rows) :
    IsOLH n j (rows.map (List.take j)) := by
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  refine ⟨by simp [hlen], ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    rw [List.length_take, hrow r' hr']; exact Nat.min_eq_left hjk
  · intro i hi
    rw [col_map_take _ j i hi]; exact hperm i (by omega)
  · intro a ha b hb hab
    rw [col_map_take _ j a ha, col_map_take _ j b hb]; exact horth a (by omega) b (by omega) hab

theorem exists_fewer {n k j : Nat} (hjk : j ≤ k) (h : ∃ D : List (List Int), IsOLH n k D) :
    ∃ D : List (List Int), IsOLH n j D :=
  let ⟨D, hD⟩ := h
  ⟨D.map (List.take j), isOLH_take n k j hjk D hD⟩

/-- If no design has `k + 1` columns, then no design has more than `k` columns. -/
theorem colsLe_of_not_has {n k : Nat} (h : ¬ HasOLH n (k + 1)) : ColsLe n k := by
  intro j D hD
  apply Nat.le_of_not_lt
  intro hlt
  exact h (exists_fewer (Nat.succ_le_of_lt hlt) ⟨D, hD⟩)

end OLH
