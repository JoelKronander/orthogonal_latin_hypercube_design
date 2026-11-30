import OLH

/-!
Stacking for nine columns.  A 16 x 9 block `blockY` whose columns are signed rearrangements of sixteen
variables and are orthogonal for all values takes an orthogonal Latin hypercube with `n` runs and
9 columns to one with `n + 32` runs and 9 columns (`stack32_isOLH`).  The block comes from the
8 x 8 orthogonal design in `OLH.lean` by one doubling step.

Core Lean 4 only, checked with Lean 4.24.0.  No `sorry`, no `native_decide`.
-/

namespace OLH

/-- A 16 x 9 block in sixteen variables. -/
def blockY (x : Nat → Int) : List (List Int) := [
  [x 0, -x 2, -x 6, -x 4, -x 14, x 12, x 8, x 10, x 1],
  [x 1, x 3, x 7, x 5, x 15, -x 13, -x 9, -x 11, -x 0],
  [x 2, x 0, -x 4, x 6, -x 12, -x 14, -x 10, x 8, x 3],
  [x 3, -x 1, x 5, -x 7, x 13, x 15, x 11, -x 9, -x 2],
  [x 4, -x 6, x 2, x 0, -x 10, -x 8, x 12, -x 14, x 5],
  [x 5, x 7, -x 3, -x 1, x 11, x 9, -x 13, x 15, -x 4],
  [x 6, x 4, x 0, -x 2, -x 8, x 10, -x 14, -x 12, x 7],
  [x 7, -x 5, -x 1, x 3, x 9, -x 11, x 15, x 13, -x 6],
  [x 8, -x 10, -x 14, x 12, x 6, x 4, -x 0, -x 2, x 9],
  [x 9, x 11, x 15, -x 13, -x 7, -x 5, x 1, x 3, -x 8],
  [x 10, x 8, -x 12, -x 14, x 4, -x 6, x 2, -x 0, x 11],
  [x 11, -x 9, x 13, x 15, -x 5, x 7, -x 3, x 1, -x 10],
  [x 12, -x 14, x 10, -x 8, x 2, -x 0, -x 4, x 6, x 13],
  [x 13, x 15, -x 11, x 9, -x 3, x 1, x 5, -x 7, -x 12],
  [x 14, x 12, x 8, x 10, x 0, x 2, x 6, x 4, x 15],
  [x 15, -x 13, -x 9, -x 11, -x 1, -x 3, -x 7, -x 5, -x 14]]

/-- Its negative, written out. -/
def blockYn (x : Nat → Int) : List (List Int) := [
  [-x 0, x 2, x 6, x 4, x 14, -x 12, -x 8, -x 10, -x 1],
  [-x 1, -x 3, -x 7, -x 5, -x 15, x 13, x 9, x 11, x 0],
  [-x 2, -x 0, x 4, -x 6, x 12, x 14, x 10, -x 8, -x 3],
  [-x 3, x 1, -x 5, x 7, -x 13, -x 15, -x 11, x 9, x 2],
  [-x 4, x 6, -x 2, -x 0, x 10, x 8, -x 12, x 14, -x 5],
  [-x 5, -x 7, x 3, x 1, -x 11, -x 9, x 13, -x 15, x 4],
  [-x 6, -x 4, -x 0, x 2, x 8, -x 10, x 14, x 12, -x 7],
  [-x 7, x 5, x 1, -x 3, -x 9, x 11, -x 15, -x 13, x 6],
  [-x 8, x 10, x 14, -x 12, -x 6, -x 4, x 0, x 2, -x 9],
  [-x 9, -x 11, -x 15, x 13, x 7, x 5, -x 1, -x 3, x 8],
  [-x 10, -x 8, x 12, x 14, -x 4, x 6, -x 2, x 0, -x 11],
  [-x 11, x 9, -x 13, -x 15, x 5, -x 7, x 3, -x 1, x 10],
  [-x 12, x 14, -x 10, x 8, -x 2, x 0, x 4, -x 6, -x 13],
  [-x 13, -x 15, x 11, -x 9, x 3, -x 1, -x 5, x 7, x 12],
  [-x 14, -x 12, -x 8, -x 10, -x 0, -x 2, -x 6, -x 4, -x 15],
  [-x 15, x 13, x 9, x 11, x 1, x 3, x 7, x 5, x 14]]

/-- From an `n`-run design with 9 columns to an `(n+32)`-run design with 9 columns. -/
def stack32 (n : Nat) (rows : List (List Int)) : List (List Int) :=
  rows ++ (blockY (outer n) ++ blockYn (outer n))

/-- `x k` for `k < 16` and `-x (k-16)` for `16 ≤ k < 32`: the thirty-two new levels, indexed. -/
def sg16 (x : Nat → Int) (k : Nat) : Int := if k < 16 then x k else -x (k - 16)

theorem ycol_0 (x : Nat → Int) :
    col (blockY x ++ blockYn x) 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List Nat).map (sg16 x) := by rfl

theorem ycol_1 (x : Nat → Int) :
    col (blockY x ++ blockYn x) 1 = ([18, 3, 0, 17, 22, 7, 4, 21, 26, 11, 8, 25, 30, 15, 12, 29, 2, 19, 16, 1, 6, 23, 20, 5, 10, 27, 24, 9, 14, 31, 28, 13] : List Nat).map (sg16 x) := by rfl

theorem ycol_2 (x : Nat → Int) :
    col (blockY x ++ blockYn x) 2 = ([22, 7, 20, 5, 2, 19, 0, 17, 30, 15, 28, 13, 10, 27, 8, 25, 6, 23, 4, 21, 18, 3, 16, 1, 14, 31, 12, 29, 26, 11, 24, 9] : List Nat).map (sg16 x) := by rfl

theorem ycol_3 (x : Nat → Int) :
    col (blockY x ++ blockYn x) 3 = ([20, 5, 6, 23, 0, 17, 18, 3, 12, 29, 30, 15, 24, 9, 10, 27, 4, 21, 22, 7, 16, 1, 2, 19, 28, 13, 14, 31, 8, 25, 26, 11] : List Nat).map (sg16 x) := by rfl

theorem ycol_4 (x : Nat → Int) :
    col (blockY x ++ blockYn x) 4 = ([30, 15, 28, 13, 26, 11, 24, 9, 6, 23, 4, 21, 2, 19, 0, 17, 14, 31, 12, 29, 10, 27, 8, 25, 22, 7, 20, 5, 18, 3, 16, 1] : List Nat).map (sg16 x) := by rfl

theorem ycol_5 (x : Nat → Int) :
    col (blockY x ++ blockYn x) 5 = ([12, 29, 30, 15, 24, 9, 10, 27, 4, 21, 22, 7, 16, 1, 2, 19, 28, 13, 14, 31, 8, 25, 26, 11, 20, 5, 6, 23, 0, 17, 18, 3] : List Nat).map (sg16 x) := by rfl

theorem ycol_6 (x : Nat → Int) :
    col (blockY x ++ blockYn x) 6 = ([8, 25, 26, 11, 12, 29, 30, 15, 16, 1, 2, 19, 20, 5, 6, 23, 24, 9, 10, 27, 28, 13, 14, 31, 0, 17, 18, 3, 4, 21, 22, 7] : List Nat).map (sg16 x) := by rfl

theorem ycol_7 (x : Nat → Int) :
    col (blockY x ++ blockYn x) 7 = ([10, 27, 8, 25, 30, 15, 28, 13, 18, 3, 16, 1, 6, 23, 4, 21, 26, 11, 24, 9, 14, 31, 12, 29, 2, 19, 0, 17, 22, 7, 20, 5] : List Nat).map (sg16 x) := by rfl

theorem ycol_8 (x : Nat → Int) :
    col (blockY x ++ blockYn x) 8 = ([1, 16, 3, 18, 5, 20, 7, 22, 9, 24, 11, 26, 13, 28, 15, 30, 17, 0, 19, 2, 21, 4, 23, 6, 25, 8, 27, 10, 29, 12, 31, 14] : List Nat).map (sg16 x) := by rfl

set_option maxRecDepth 100000 in
theorem yblock_perm (x : Nat → Int) (j : Nat) (hj : j < 9) :
    (col (blockY x ++ blockYn x) j).Perm ((List.range 32).map (sg16 x)) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ycol_0]; exact List.Perm.map _ (by decide)
  · rw [ycol_1]; exact List.Perm.map _ (by decide)
  · rw [ycol_2]; exact List.Perm.map _ (by decide)
  · rw [ycol_3]; exact List.Perm.map _ (by decide)
  · rw [ycol_4]; exact List.Perm.map _ (by decide)
  · rw [ycol_5]; exact List.Perm.map _ (by decide)
  · rw [ycol_6]; exact List.Perm.map _ (by decide)
  · rw [ycol_7]; exact List.Perm.map _ (by decide)
  · rw [ycol_8]; exact List.Perm.map _ (by decide)

theorem yorth_0_1 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 0) (col (blockY x ++ blockYn x) 1) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_0_2 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 0) (col (blockY x ++ blockYn x) 2) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_0_3 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 0) (col (blockY x ++ blockYn x) 3) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_0_4 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 0) (col (blockY x ++ blockYn x) 4) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_0_5 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 0) (col (blockY x ++ blockYn x) 5) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_0_6 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 0) (col (blockY x ++ blockYn x) 6) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_0_7 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 0) (col (blockY x ++ blockYn x) 7) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_0_8 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 0) (col (blockY x ++ blockYn x) 8) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_1_0 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 1) (col (blockY x ++ blockYn x) 0) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_1_2 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 1) (col (blockY x ++ blockYn x) 2) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_1_3 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 1) (col (blockY x ++ blockYn x) 3) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_1_4 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 1) (col (blockY x ++ blockYn x) 4) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_1_5 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 1) (col (blockY x ++ blockYn x) 5) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_1_6 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 1) (col (blockY x ++ blockYn x) 6) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_1_7 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 1) (col (blockY x ++ blockYn x) 7) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_1_8 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 1) (col (blockY x ++ blockYn x) 8) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_2_0 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 2) (col (blockY x ++ blockYn x) 0) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_2_1 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 2) (col (blockY x ++ blockYn x) 1) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_2_3 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 2) (col (blockY x ++ blockYn x) 3) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_2_4 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 2) (col (blockY x ++ blockYn x) 4) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_2_5 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 2) (col (blockY x ++ blockYn x) 5) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_2_6 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 2) (col (blockY x ++ blockYn x) 6) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_2_7 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 2) (col (blockY x ++ blockYn x) 7) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_2_8 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 2) (col (blockY x ++ blockYn x) 8) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_3_0 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 3) (col (blockY x ++ blockYn x) 0) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_3_1 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 3) (col (blockY x ++ blockYn x) 1) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_3_2 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 3) (col (blockY x ++ blockYn x) 2) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_3_4 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 3) (col (blockY x ++ blockYn x) 4) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_3_5 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 3) (col (blockY x ++ blockYn x) 5) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_3_6 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 3) (col (blockY x ++ blockYn x) 6) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_3_7 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 3) (col (blockY x ++ blockYn x) 7) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_3_8 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 3) (col (blockY x ++ blockYn x) 8) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_4_0 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 4) (col (blockY x ++ blockYn x) 0) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_4_1 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 4) (col (blockY x ++ blockYn x) 1) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_4_2 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 4) (col (blockY x ++ blockYn x) 2) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_4_3 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 4) (col (blockY x ++ blockYn x) 3) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_4_5 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 4) (col (blockY x ++ blockYn x) 5) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_4_6 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 4) (col (blockY x ++ blockYn x) 6) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_4_7 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 4) (col (blockY x ++ blockYn x) 7) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_4_8 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 4) (col (blockY x ++ blockYn x) 8) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_5_0 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 5) (col (blockY x ++ blockYn x) 0) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_5_1 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 5) (col (blockY x ++ blockYn x) 1) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_5_2 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 5) (col (blockY x ++ blockYn x) 2) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_5_3 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 5) (col (blockY x ++ blockYn x) 3) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_5_4 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 5) (col (blockY x ++ blockYn x) 4) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_5_6 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 5) (col (blockY x ++ blockYn x) 6) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_5_7 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 5) (col (blockY x ++ blockYn x) 7) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_5_8 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 5) (col (blockY x ++ blockYn x) 8) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_6_0 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 6) (col (blockY x ++ blockYn x) 0) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_6_1 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 6) (col (blockY x ++ blockYn x) 1) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_6_2 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 6) (col (blockY x ++ blockYn x) 2) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_6_3 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 6) (col (blockY x ++ blockYn x) 3) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_6_4 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 6) (col (blockY x ++ blockYn x) 4) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_6_5 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 6) (col (blockY x ++ blockYn x) 5) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_6_7 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 6) (col (blockY x ++ blockYn x) 7) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_6_8 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 6) (col (blockY x ++ blockYn x) 8) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_7_0 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 7) (col (blockY x ++ blockYn x) 0) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_7_1 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 7) (col (blockY x ++ blockYn x) 1) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_7_2 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 7) (col (blockY x ++ blockYn x) 2) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_7_3 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 7) (col (blockY x ++ blockYn x) 3) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_7_4 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 7) (col (blockY x ++ blockYn x) 4) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_7_5 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 7) (col (blockY x ++ blockYn x) 5) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_7_6 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 7) (col (blockY x ++ blockYn x) 6) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_7_8 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 7) (col (blockY x ++ blockYn x) 8) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_8_0 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 8) (col (blockY x ++ blockYn x) 0) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_8_1 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 8) (col (blockY x ++ blockYn x) 1) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_8_2 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 8) (col (blockY x ++ blockYn x) 2) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_8_3 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 8) (col (blockY x ++ blockYn x) 3) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_8_4 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 8) (col (blockY x ++ blockYn x) 4) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_8_5 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 8) (col (blockY x ++ blockYn x) 5) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_8_6 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 8) (col (blockY x ++ blockYn x) 6) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yorth_8_7 (x : Nat → Int) :
    dot (col (blockY x ++ blockYn x) 8) (col (blockY x ++ blockYn x) 7) = 0 := by
  simp [col, blockY, blockYn, dot]
  grind

theorem yblock_orth (x : Nat → Int) : ∀ (i j : Nat), i < 9 → j < 9 → i ≠ j →
    dot (col (blockY x ++ blockYn x) i) (col (blockY x ++ blockYn x) j) = 0
  | 0, 0, _, _, h => absurd rfl h
  | 0, 1, _, _, _ => yorth_0_1 x
  | 0, 2, _, _, _ => yorth_0_2 x
  | 0, 3, _, _, _ => yorth_0_3 x
  | 0, 4, _, _, _ => yorth_0_4 x
  | 0, 5, _, _, _ => yorth_0_5 x
  | 0, 6, _, _, _ => yorth_0_6 x
  | 0, 7, _, _, _ => yorth_0_7 x
  | 0, 8, _, _, _ => yorth_0_8 x
  | 1, 0, _, _, _ => yorth_1_0 x
  | 1, 1, _, _, h => absurd rfl h
  | 1, 2, _, _, _ => yorth_1_2 x
  | 1, 3, _, _, _ => yorth_1_3 x
  | 1, 4, _, _, _ => yorth_1_4 x
  | 1, 5, _, _, _ => yorth_1_5 x
  | 1, 6, _, _, _ => yorth_1_6 x
  | 1, 7, _, _, _ => yorth_1_7 x
  | 1, 8, _, _, _ => yorth_1_8 x
  | 2, 0, _, _, _ => yorth_2_0 x
  | 2, 1, _, _, _ => yorth_2_1 x
  | 2, 2, _, _, h => absurd rfl h
  | 2, 3, _, _, _ => yorth_2_3 x
  | 2, 4, _, _, _ => yorth_2_4 x
  | 2, 5, _, _, _ => yorth_2_5 x
  | 2, 6, _, _, _ => yorth_2_6 x
  | 2, 7, _, _, _ => yorth_2_7 x
  | 2, 8, _, _, _ => yorth_2_8 x
  | 3, 0, _, _, _ => yorth_3_0 x
  | 3, 1, _, _, _ => yorth_3_1 x
  | 3, 2, _, _, _ => yorth_3_2 x
  | 3, 3, _, _, h => absurd rfl h
  | 3, 4, _, _, _ => yorth_3_4 x
  | 3, 5, _, _, _ => yorth_3_5 x
  | 3, 6, _, _, _ => yorth_3_6 x
  | 3, 7, _, _, _ => yorth_3_7 x
  | 3, 8, _, _, _ => yorth_3_8 x
  | 4, 0, _, _, _ => yorth_4_0 x
  | 4, 1, _, _, _ => yorth_4_1 x
  | 4, 2, _, _, _ => yorth_4_2 x
  | 4, 3, _, _, _ => yorth_4_3 x
  | 4, 4, _, _, h => absurd rfl h
  | 4, 5, _, _, _ => yorth_4_5 x
  | 4, 6, _, _, _ => yorth_4_6 x
  | 4, 7, _, _, _ => yorth_4_7 x
  | 4, 8, _, _, _ => yorth_4_8 x
  | 5, 0, _, _, _ => yorth_5_0 x
  | 5, 1, _, _, _ => yorth_5_1 x
  | 5, 2, _, _, _ => yorth_5_2 x
  | 5, 3, _, _, _ => yorth_5_3 x
  | 5, 4, _, _, _ => yorth_5_4 x
  | 5, 5, _, _, h => absurd rfl h
  | 5, 6, _, _, _ => yorth_5_6 x
  | 5, 7, _, _, _ => yorth_5_7 x
  | 5, 8, _, _, _ => yorth_5_8 x
  | 6, 0, _, _, _ => yorth_6_0 x
  | 6, 1, _, _, _ => yorth_6_1 x
  | 6, 2, _, _, _ => yorth_6_2 x
  | 6, 3, _, _, _ => yorth_6_3 x
  | 6, 4, _, _, _ => yorth_6_4 x
  | 6, 5, _, _, _ => yorth_6_5 x
  | 6, 6, _, _, h => absurd rfl h
  | 6, 7, _, _, _ => yorth_6_7 x
  | 6, 8, _, _, _ => yorth_6_8 x
  | 7, 0, _, _, _ => yorth_7_0 x
  | 7, 1, _, _, _ => yorth_7_1 x
  | 7, 2, _, _, _ => yorth_7_2 x
  | 7, 3, _, _, _ => yorth_7_3 x
  | 7, 4, _, _, _ => yorth_7_4 x
  | 7, 5, _, _, _ => yorth_7_5 x
  | 7, 6, _, _, _ => yorth_7_6 x
  | 7, 7, _, _, h => absurd rfl h
  | 7, 8, _, _, _ => yorth_7_8 x
  | 8, 0, _, _, _ => yorth_8_0 x
  | 8, 1, _, _, _ => yorth_8_1 x
  | 8, 2, _, _, _ => yorth_8_2 x
  | 8, 3, _, _, _ => yorth_8_3 x
  | 8, 4, _, _, _ => yorth_8_4 x
  | 8, 5, _, _, _ => yorth_8_5 x
  | 8, 6, _, _, _ => yorth_8_6 x
  | 8, 7, _, _, _ => yorth_8_7 x
  | 8, 8, _, _, h => absurd rfl h
  | i + 9, _, h, _, _ => absurd h (by omega)
  | _, j + 9, _, h, _ => absurd h (by omega)

theorem outer_levels16 (n : Nat) :
    (List.range 32).map (sg16 (outer n)) =
      (List.range 16).map (outer n) ++ (List.range 16).map (fun k => -outer n k) := by
  rfl

theorem levels_split16 (n : Nat) :
    levels (n + 32) =
      (List.range 16).map (fun k => -outer n (15 - k)) ++ (levels n ++ (List.range 16).map (outer n)) := by
  have e : n + 32 = 16 + (n + 16) := by omega
  unfold levels
  rw [e, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k hk
    have hk' := List.mem_range.mp hk
    simp only [outer]
    omega
  · congr 1
    · apply List.map_congr_left
      intro k _
      simp only [Function.comp]
      omega
    · apply List.map_congr_left
      intro k _
      simp only [Function.comp, outer]
      omega

theorem levels_perm16 (n : Nat) :
    (levels (n + 32)).Perm (levels n ++ (List.range 32).map (sg16 (outer n))) := by
  rw [levels_split16, outer_levels16]
  have hA : ((List.range 16).map (fun k => -outer n (15 - k))).Perm
      ((List.range 16).map (fun k => -outer n k)) := by
    have e : (List.range 16).map (fun k => -outer n (15 - k)) =
        ([15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] : List Nat).map (fun k => -outer n k) := by rfl
    rw [e]
    exact List.Perm.map _ (by decide)
  refine List.perm_append_comm.trans ?_
  rw [List.append_assoc]
  exact (List.Perm.refl _).append ((List.Perm.refl _).append hA)

/-- **Stacking nine columns.** An orthogonal Latin hypercube with `n` runs and 9 columns gives one
with `n + 32` runs and 9 columns. -/
theorem stack32_isOLH (n : Nat) (rows : List (List Int)) (h : IsOLH n 9 rows) :
    IsOLH (n + 32) 9 (stack32 n rows) := by
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [stack32, blockY, blockYn, hlen]
  · intro r hr
    simp only [stack32, List.mem_append] at hr
    rcases hr with hr | hr | hr
    · exact hrow r hr
    · simp [blockY] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp [blockYn] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro j hj
    unfold stack32
    rw [col_append]
    exact ((hperm j hj).append (yblock_perm (outer n) j hj)).trans (levels_perm16 n).symm
  · intro i hi j hj hij
    unfold stack32
    rw [col_append rows _ i, col_append rows _ j, dot_append _ _ _ _ (by simp [col]),
      horth i hi j hj hij, yblock_orth (outer n) i j hi hj hij]
    rfl

/-- If 9 columns are possible with `n` runs, they are possible with `n + 32` runs. -/
theorem exists_add32 {n : Nat} (h : ∃ D : List (List Int), IsOLH n 9 D) :
    ∃ D : List (List Int), IsOLH (n + 32) 9 D :=
  let ⟨D, hD⟩ := h
  ⟨stack32 n D, stack32_isOLH n D hD⟩

/-- Hence for `n0 + 32 t` runs, for every `t`. -/
theorem exists_family9 (n0 : Nat) (h : ∃ D : List (List Int), IsOLH n0 9 D) :
    ∀ t : Nat, ∃ D : List (List Int), IsOLH (n0 + 32 * t) 9 D
  | 0 => h
  | t + 1 => by
      have ih := exists_add32 (exists_family9 n0 h t)
      have e : n0 + 32 * (t + 1) = n0 + 32 * t + 32 := by omega
      rw [e]; exact ih

#print axioms stack32_isOLH
#print axioms exists_family9

end OLH
