import OLH

/-!
# A cheap way to check the orthogonality of a large design in the kernel

`gramRow rows i k` computes, in one pass over the rows, the inner products of column `i` with all `k`
columns.  `orth_of_rowOK` turns the Boolean check `rowOK` of that row into the orthogonality of column `i`
with every other column.  (Lean keeps the memory of every kernel evaluation until the file ends, so a large
design is checked in several small files.)
-/

namespace OLH

/-- `acc + c • r`, entry by entry. -/
def addScaled (c : Int) : List Int → List Int → List Int
  | a :: as, x :: xs => (a + c * x) :: addScaled c as xs
  | _, _ => []

theorem length_addScaled (c : Int) : ∀ (acc r : List Int), acc.length = r.length →
    (addScaled c acc r).length = acc.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, x :: xs, h => by
      have h' : as.length = xs.length := by simpa using h
      simp [addScaled, length_addScaled c as xs h']

theorem getD_addScaled (c : Int) : ∀ (acc r : List Int) (j : Nat), j < acc.length → j < r.length →
    (addScaled c acc r).getD j 0 = acc.getD j 0 + c * r.getD j 0
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, x :: xs, 0, _, _ => by simp [addScaled]
  | a :: as, x :: xs, j + 1, h1, h2 => by
      have h1' : j < as.length := by simpa using h1
      have h2' : j < xs.length := by simpa using h2
      simpa [addScaled] using getD_addScaled c as xs j h1' h2'

theorem getD_replicate_zero : ∀ (k j : Nat), (List.replicate k (0 : Int)).getD j 0 = 0
  | 0, _ => by simp
  | k + 1, 0 => by simp [List.replicate_succ]
  | k + 1, j + 1 => by simpa [List.replicate_succ] using getD_replicate_zero k j

/-- Inner products of column `i` with columns `0, …, k-1`. -/
def gramRow (rows : List (List Int)) (i k : Nat) : List Int :=
  rows.foldl (fun acc r => addScaled (r.getD i 0) acc r) (List.replicate k 0)

theorem foldl_getD (i k : Nat) : ∀ (rows : List (List Int)) (acc : List Int),
    (∀ r ∈ rows, r.length = k) → acc.length = k → ∀ j, j < k →
    (rows.foldl (fun acc r => addScaled (r.getD i 0) acc r) acc).getD j 0
      = acc.getD j 0 + dot (col rows i) (col rows j)
  | [], acc, _, _, j, _ => by simp [col, dot]
  | r :: rows, acc, hr, hacc, j, hj => by
      have hrl : r.length = k := hr r (by simp)
      have hrest : ∀ r' ∈ rows, r'.length = k := fun r' h' => hr r' (by simp [h'])
      have hlen : (addScaled (r.getD i 0) acc r).length = k := by
        rw [length_addScaled _ _ _ (by rw [hacc, hrl]), hacc]
      have ih := foldl_getD i k rows (addScaled (r.getD i 0) acc r) hrest hlen j hj
      have hstep := getD_addScaled (r.getD i 0) acc r j (by rw [hacc]; exact hj) (by rw [hrl]; exact hj)
      have hcol : dot (col (r :: rows) i) (col (r :: rows) j)
          = r.getD i 0 * r.getD j 0 + dot (col rows i) (col rows j) := by simp [col, dot]
      rw [List.foldl_cons, ih, hstep, hcol]; omega

theorem gramRow_getD (rows : List (List Int)) (i k : Nat) (hr : ∀ r ∈ rows, r.length = k)
    (j : Nat) (hj : j < k) : (gramRow rows i k).getD j 0 = dot (col rows i) (col rows j) := by
  have h := foldl_getD i k rows (List.replicate k 0) hr (by simp) j hj
  rw [getD_replicate_zero] at h
  simpa [gramRow] using h

/-- All off-diagonal entries of row `i` of the Gram matrix vanish. -/
def rowOK (g : List Int) (i k : Nat) : Bool :=
  (List.range k).all (fun j => j == i || g.getD j 0 == 0)

theorem orth_of_rowOK (rows : List (List Int)) (i k : Nat) (hr : ∀ r ∈ rows, r.length = k)
    (h : rowOK (gramRow rows i k) i k = true) :
    ∀ j, j < k → i ≠ j → dot (col rows i) (col rows j) = 0 := by
  intro j hj hij
  have h2 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have h3 : (gramRow rows i k).getD j 0 = 0 := by
    rcases Bool.or_eq_true _ _ |>.mp h2 with h4 | h4
    · exact absurd (beq_iff_eq.mp h4).symm hij
    · exact beq_iff_eq.mp h4
  rw [gramRow_getD rows i k hr j hj] at h3
  exact h3

end OLH
