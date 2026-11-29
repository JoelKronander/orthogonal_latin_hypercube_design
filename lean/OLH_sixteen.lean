import OLH_nine

/-!
Stacking for up to sixteen columns.  `blockZ` is a 16 x 16 block of signed levels.  With the sixteen
consecutive outer levels `outer n 0, ..., outer n 15` substituted, its columns are orthogonal for every
`n` (`zorth`); they are not orthogonal for arbitrary values of the variables.  Adding the block and its
negative to an orthogonal Latin hypercube with `n` runs and `k ≤ 16` columns gives one with `n + 32`
runs and `k` columns (`stack32_le16`).

The block is S ∘ T for the sign matrix S and the level matrix T built by the doubling
S' = [S, -S*; S, S*], T' = [T, T + m; T + m, T], starting from S = [1 1; 1 -1], T = [1 2; 2 1],
where S* is S with its top half negated.

Core Lean 4 only, checked with Lean 4.24.0.  No `sorry`, no `native_decide`.
-/

namespace OLH

/-- The 16 x 16 block, in sixteen variables. -/
def blockZ (x : Nat → Int) : List (List Int) := [
  [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 14, x 15],
  [x 1, -x 0, -x 3, x 2, x 5, -x 4, -x 7, x 6, x 9, -x 8, -x 11, x 10, x 13, -x 12, -x 15, x 14],
  [x 2, x 3, -x 0, -x 1, -x 6, -x 7, x 4, x 5, x 10, x 11, -x 8, -x 9, -x 14, -x 15, x 12, x 13],
  [x 3, -x 2, x 1, -x 0, -x 7, x 6, -x 5, x 4, x 11, -x 10, x 9, -x 8, -x 15, x 14, -x 13, x 12],
  [x 4, x 5, x 6, x 7, -x 0, -x 1, -x 2, -x 3, -x 12, -x 13, -x 14, -x 15, x 8, x 9, x 10, x 11],
  [x 5, -x 4, -x 7, x 6, -x 1, x 0, x 3, -x 2, -x 13, x 12, x 15, -x 14, x 9, -x 8, -x 11, x 10],
  [x 6, x 7, -x 4, -x 5, x 2, x 3, -x 0, -x 1, -x 14, -x 15, x 12, x 13, -x 10, -x 11, x 8, x 9],
  [x 7, -x 6, x 5, -x 4, x 3, -x 2, x 1, -x 0, -x 15, x 14, -x 13, x 12, -x 11, x 10, -x 9, x 8],
  [x 8, x 9, x 10, x 11, x 12, x 13, x 14, x 15, -x 0, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, -x 7],
  [x 9, -x 8, -x 11, x 10, x 13, -x 12, -x 15, x 14, -x 1, x 0, x 3, -x 2, -x 5, x 4, x 7, -x 6],
  [x 10, x 11, -x 8, -x 9, -x 14, -x 15, x 12, x 13, -x 2, -x 3, x 0, x 1, x 6, x 7, -x 4, -x 5],
  [x 11, -x 10, x 9, -x 8, -x 15, x 14, -x 13, x 12, -x 3, x 2, -x 1, x 0, x 7, -x 6, x 5, -x 4],
  [x 12, x 13, x 14, x 15, -x 8, -x 9, -x 10, -x 11, x 4, x 5, x 6, x 7, -x 0, -x 1, -x 2, -x 3],
  [x 13, -x 12, -x 15, x 14, -x 9, x 8, x 11, -x 10, x 5, -x 4, -x 7, x 6, -x 1, x 0, x 3, -x 2],
  [x 14, x 15, -x 12, -x 13, x 10, x 11, -x 8, -x 9, x 6, x 7, -x 4, -x 5, x 2, x 3, -x 0, -x 1],
  [x 15, -x 14, x 13, -x 12, x 11, -x 10, x 9, -x 8, x 7, -x 6, x 5, -x 4, x 3, -x 2, x 1, -x 0]]

/-- Its negative, written out. -/
def blockZn (x : Nat → Int) : List (List Int) := [
  [-x 0, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, -x 7, -x 8, -x 9, -x 10, -x 11, -x 12, -x 13, -x 14, -x 15],
  [-x 1, x 0, x 3, -x 2, -x 5, x 4, x 7, -x 6, -x 9, x 8, x 11, -x 10, -x 13, x 12, x 15, -x 14],
  [-x 2, -x 3, x 0, x 1, x 6, x 7, -x 4, -x 5, -x 10, -x 11, x 8, x 9, x 14, x 15, -x 12, -x 13],
  [-x 3, x 2, -x 1, x 0, x 7, -x 6, x 5, -x 4, -x 11, x 10, -x 9, x 8, x 15, -x 14, x 13, -x 12],
  [-x 4, -x 5, -x 6, -x 7, x 0, x 1, x 2, x 3, x 12, x 13, x 14, x 15, -x 8, -x 9, -x 10, -x 11],
  [-x 5, x 4, x 7, -x 6, x 1, -x 0, -x 3, x 2, x 13, -x 12, -x 15, x 14, -x 9, x 8, x 11, -x 10],
  [-x 6, -x 7, x 4, x 5, -x 2, -x 3, x 0, x 1, x 14, x 15, -x 12, -x 13, x 10, x 11, -x 8, -x 9],
  [-x 7, x 6, -x 5, x 4, -x 3, x 2, -x 1, x 0, x 15, -x 14, x 13, -x 12, x 11, -x 10, x 9, -x 8],
  [-x 8, -x 9, -x 10, -x 11, -x 12, -x 13, -x 14, -x 15, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7],
  [-x 9, x 8, x 11, -x 10, -x 13, x 12, x 15, -x 14, x 1, -x 0, -x 3, x 2, x 5, -x 4, -x 7, x 6],
  [-x 10, -x 11, x 8, x 9, x 14, x 15, -x 12, -x 13, x 2, x 3, -x 0, -x 1, -x 6, -x 7, x 4, x 5],
  [-x 11, x 10, -x 9, x 8, x 15, -x 14, x 13, -x 12, x 3, -x 2, x 1, -x 0, -x 7, x 6, -x 5, x 4],
  [-x 12, -x 13, -x 14, -x 15, x 8, x 9, x 10, x 11, -x 4, -x 5, -x 6, -x 7, x 0, x 1, x 2, x 3],
  [-x 13, x 12, x 15, -x 14, x 9, -x 8, -x 11, x 10, -x 5, x 4, x 7, -x 6, x 1, -x 0, -x 3, x 2],
  [-x 14, -x 15, x 12, x 13, -x 10, -x 11, x 8, x 9, -x 6, -x 7, x 4, x 5, -x 2, -x 3, x 0, x 1],
  [-x 15, x 14, -x 13, x 12, -x 11, x 10, -x 9, x 8, -x 7, x 6, -x 5, x 4, -x 3, x 2, -x 1, x 0]]

theorem dot_comm' : ∀ (a b : List Int), dot a b = dot b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [dot, dot_comm' as bs, Int.mul_comm]

theorem zcol_0 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List Nat).map (sg16 x) := by rfl

theorem zcol_1 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 1 = ([1, 16, 3, 18, 5, 20, 7, 22, 9, 24, 11, 26, 13, 28, 15, 30, 17, 0, 19, 2, 21, 4, 23, 6, 25, 8, 27, 10, 29, 12, 31, 14] : List Nat).map (sg16 x) := by rfl

theorem zcol_2 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 2 = ([2, 19, 16, 1, 6, 23, 20, 5, 10, 27, 24, 9, 14, 31, 28, 13, 18, 3, 0, 17, 22, 7, 4, 21, 26, 11, 8, 25, 30, 15, 12, 29] : List Nat).map (sg16 x) := by rfl

theorem zcol_3 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 3 = ([3, 2, 17, 16, 7, 6, 21, 20, 11, 10, 25, 24, 15, 14, 29, 28, 19, 18, 1, 0, 23, 22, 5, 4, 27, 26, 9, 8, 31, 30, 13, 12] : List Nat).map (sg16 x) := by rfl

theorem zcol_4 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 4 = ([4, 5, 22, 23, 16, 17, 2, 3, 12, 13, 30, 31, 24, 25, 10, 11, 20, 21, 6, 7, 0, 1, 18, 19, 28, 29, 14, 15, 8, 9, 26, 27] : List Nat).map (sg16 x) := by rfl

theorem zcol_5 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 5 = ([5, 20, 23, 6, 17, 0, 3, 18, 13, 28, 31, 14, 25, 8, 11, 26, 21, 4, 7, 22, 1, 16, 19, 2, 29, 12, 15, 30, 9, 24, 27, 10] : List Nat).map (sg16 x) := by rfl

theorem zcol_6 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 6 = ([6, 23, 4, 21, 18, 3, 16, 1, 14, 31, 12, 29, 26, 11, 24, 9, 22, 7, 20, 5, 2, 19, 0, 17, 30, 15, 28, 13, 10, 27, 8, 25] : List Nat).map (sg16 x) := by rfl

theorem zcol_7 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 7 = ([7, 6, 5, 4, 19, 18, 17, 16, 15, 14, 13, 12, 27, 26, 25, 24, 23, 22, 21, 20, 3, 2, 1, 0, 31, 30, 29, 28, 11, 10, 9, 8] : List Nat).map (sg16 x) := by rfl

theorem zcol_8 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 8 = ([8, 9, 10, 11, 28, 29, 30, 31, 16, 17, 18, 19, 4, 5, 6, 7, 24, 25, 26, 27, 12, 13, 14, 15, 0, 1, 2, 3, 20, 21, 22, 23] : List Nat).map (sg16 x) := by rfl

theorem zcol_9 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 9 = ([9, 24, 11, 26, 29, 12, 31, 14, 17, 0, 19, 2, 5, 20, 7, 22, 25, 8, 27, 10, 13, 28, 15, 30, 1, 16, 3, 18, 21, 4, 23, 6] : List Nat).map (sg16 x) := by rfl

theorem zcol_10 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 10 = ([10, 27, 24, 9, 30, 15, 12, 29, 18, 3, 0, 17, 6, 23, 20, 5, 26, 11, 8, 25, 14, 31, 28, 13, 2, 19, 16, 1, 22, 7, 4, 21] : List Nat).map (sg16 x) := by rfl

theorem zcol_11 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 11 = ([11, 10, 25, 24, 31, 30, 13, 12, 19, 18, 1, 0, 7, 6, 21, 20, 27, 26, 9, 8, 15, 14, 29, 28, 3, 2, 17, 16, 23, 22, 5, 4] : List Nat).map (sg16 x) := by rfl

theorem zcol_12 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 12 = ([12, 13, 30, 31, 8, 9, 26, 27, 20, 21, 6, 7, 16, 17, 2, 3, 28, 29, 14, 15, 24, 25, 10, 11, 4, 5, 22, 23, 0, 1, 18, 19] : List Nat).map (sg16 x) := by rfl

theorem zcol_13 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 13 = ([13, 28, 31, 14, 9, 24, 27, 10, 21, 4, 7, 22, 17, 0, 3, 18, 29, 12, 15, 30, 25, 8, 11, 26, 5, 20, 23, 6, 1, 16, 19, 2] : List Nat).map (sg16 x) := by rfl

theorem zcol_14 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 14 = ([14, 31, 12, 29, 10, 27, 8, 25, 22, 7, 20, 5, 18, 3, 16, 1, 30, 15, 28, 13, 26, 11, 24, 9, 6, 23, 4, 21, 2, 19, 0, 17] : List Nat).map (sg16 x) := by rfl

theorem zcol_15 (x : Nat → Int) :
    col (blockZ x ++ blockZn x) 15 = ([15, 14, 13, 12, 11, 10, 9, 8, 23, 22, 21, 20, 19, 18, 17, 16, 31, 30, 29, 28, 27, 26, 25, 24, 7, 6, 5, 4, 3, 2, 1, 0] : List Nat).map (sg16 x) := by rfl

set_option maxRecDepth 100000 in
theorem zblock_perm (x : Nat → Int) (j : Nat) (hj : j < 16) :
    (col (blockZ x ++ blockZn x) j).Perm ((List.range 32).map (sg16 x)) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10
      ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [zcol_0]; exact List.Perm.map _ (by decide)
  · rw [zcol_1]; exact List.Perm.map _ (by decide)
  · rw [zcol_2]; exact List.Perm.map _ (by decide)
  · rw [zcol_3]; exact List.Perm.map _ (by decide)
  · rw [zcol_4]; exact List.Perm.map _ (by decide)
  · rw [zcol_5]; exact List.Perm.map _ (by decide)
  · rw [zcol_6]; exact List.Perm.map _ (by decide)
  · rw [zcol_7]; exact List.Perm.map _ (by decide)
  · rw [zcol_8]; exact List.Perm.map _ (by decide)
  · rw [zcol_9]; exact List.Perm.map _ (by decide)
  · rw [zcol_10]; exact List.Perm.map _ (by decide)
  · rw [zcol_11]; exact List.Perm.map _ (by decide)
  · rw [zcol_12]; exact List.Perm.map _ (by decide)
  · rw [zcol_13]; exact List.Perm.map _ (by decide)
  · rw [zcol_14]; exact List.Perm.map _ (by decide)
  · rw [zcol_15]; exact List.Perm.map _ (by decide)

theorem zorth_0_1 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 1) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_2 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 2) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_3 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 3) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_4 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 4) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_5 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 5) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_6 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 6) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_7 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 7) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_8 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 8) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_9 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 9) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_0_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 0) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_2 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 2) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_3 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 3) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_4 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 4) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_5 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 5) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_6 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 6) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_7 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 7) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_8 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 8) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_9 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 9) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_1_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 1) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_3 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 3) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_4 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 4) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_5 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 5) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_6 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 6) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_7 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 7) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_8 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 8) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_9 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 9) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_2_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 2) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_4 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 4) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_5 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 5) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_6 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 6) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_7 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 7) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_8 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 8) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_9 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 9) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_3_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 3) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_5 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 5) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_6 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 6) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_7 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 7) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_8 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 8) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_9 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 9) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_4_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 4) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_6 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 6) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_7 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 7) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_8 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 8) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_9 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 9) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_5_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 5) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_6_7 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 6) (col (blockZ (outer n) ++ blockZn (outer n)) 7) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_6_8 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 6) (col (blockZ (outer n) ++ blockZn (outer n)) 8) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_6_9 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 6) (col (blockZ (outer n) ++ blockZn (outer n)) 9) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_6_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 6) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_6_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 6) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_6_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 6) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_6_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 6) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_6_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 6) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_6_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 6) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_7_8 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 7) (col (blockZ (outer n) ++ blockZn (outer n)) 8) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_7_9 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 7) (col (blockZ (outer n) ++ blockZn (outer n)) 9) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_7_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 7) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_7_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 7) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_7_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 7) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_7_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 7) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_7_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 7) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_7_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 7) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_8_9 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 8) (col (blockZ (outer n) ++ blockZn (outer n)) 9) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_8_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 8) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_8_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 8) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_8_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 8) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_8_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 8) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_8_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 8) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_8_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 8) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_9_10 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 9) (col (blockZ (outer n) ++ blockZn (outer n)) 10) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_9_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 9) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_9_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 9) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_9_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 9) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_9_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 9) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_9_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 9) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_10_11 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 10) (col (blockZ (outer n) ++ blockZn (outer n)) 11) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_10_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 10) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_10_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 10) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_10_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 10) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_10_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 10) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_11_12 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 11) (col (blockZ (outer n) ++ blockZn (outer n)) 12) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_11_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 11) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_11_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 11) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_11_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 11) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_12_13 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 12) (col (blockZ (outer n) ++ blockZn (outer n)) 13) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_12_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 12) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_12_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 12) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_13_14 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 13) (col (blockZ (outer n) ++ blockZn (outer n)) 14) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_13_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 13) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zorth_14_15 (n : Nat) :
    dot (col (blockZ (outer n) ++ blockZn (outer n)) 14) (col (blockZ (outer n) ++ blockZn (outer n)) 15) = 0 := by
  simp [col, blockZ, blockZn, dot, outer]
  grind

theorem zblock_orth (n : Nat) : ∀ (i j : Nat), i < 16 → j < 16 → i ≠ j →
    dot (col (blockZ (outer n) ++ blockZn (outer n)) i) (col (blockZ (outer n) ++ blockZn (outer n)) j) = 0
  | 0, 0, _, _, h => absurd rfl h
  | 0, 1, _, _, _ => zorth_0_1 n
  | 0, 2, _, _, _ => zorth_0_2 n
  | 0, 3, _, _, _ => zorth_0_3 n
  | 0, 4, _, _, _ => zorth_0_4 n
  | 0, 5, _, _, _ => zorth_0_5 n
  | 0, 6, _, _, _ => zorth_0_6 n
  | 0, 7, _, _, _ => zorth_0_7 n
  | 0, 8, _, _, _ => zorth_0_8 n
  | 0, 9, _, _, _ => zorth_0_9 n
  | 0, 10, _, _, _ => zorth_0_10 n
  | 0, 11, _, _, _ => zorth_0_11 n
  | 0, 12, _, _, _ => zorth_0_12 n
  | 0, 13, _, _, _ => zorth_0_13 n
  | 0, 14, _, _, _ => zorth_0_14 n
  | 0, 15, _, _, _ => zorth_0_15 n
  | 1, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_1 n)
  | 1, 1, _, _, h => absurd rfl h
  | 1, 2, _, _, _ => zorth_1_2 n
  | 1, 3, _, _, _ => zorth_1_3 n
  | 1, 4, _, _, _ => zorth_1_4 n
  | 1, 5, _, _, _ => zorth_1_5 n
  | 1, 6, _, _, _ => zorth_1_6 n
  | 1, 7, _, _, _ => zorth_1_7 n
  | 1, 8, _, _, _ => zorth_1_8 n
  | 1, 9, _, _, _ => zorth_1_9 n
  | 1, 10, _, _, _ => zorth_1_10 n
  | 1, 11, _, _, _ => zorth_1_11 n
  | 1, 12, _, _, _ => zorth_1_12 n
  | 1, 13, _, _, _ => zorth_1_13 n
  | 1, 14, _, _, _ => zorth_1_14 n
  | 1, 15, _, _, _ => zorth_1_15 n
  | 2, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_2 n)
  | 2, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_2 n)
  | 2, 2, _, _, h => absurd rfl h
  | 2, 3, _, _, _ => zorth_2_3 n
  | 2, 4, _, _, _ => zorth_2_4 n
  | 2, 5, _, _, _ => zorth_2_5 n
  | 2, 6, _, _, _ => zorth_2_6 n
  | 2, 7, _, _, _ => zorth_2_7 n
  | 2, 8, _, _, _ => zorth_2_8 n
  | 2, 9, _, _, _ => zorth_2_9 n
  | 2, 10, _, _, _ => zorth_2_10 n
  | 2, 11, _, _, _ => zorth_2_11 n
  | 2, 12, _, _, _ => zorth_2_12 n
  | 2, 13, _, _, _ => zorth_2_13 n
  | 2, 14, _, _, _ => zorth_2_14 n
  | 2, 15, _, _, _ => zorth_2_15 n
  | 3, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_3 n)
  | 3, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_3 n)
  | 3, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_3 n)
  | 3, 3, _, _, h => absurd rfl h
  | 3, 4, _, _, _ => zorth_3_4 n
  | 3, 5, _, _, _ => zorth_3_5 n
  | 3, 6, _, _, _ => zorth_3_6 n
  | 3, 7, _, _, _ => zorth_3_7 n
  | 3, 8, _, _, _ => zorth_3_8 n
  | 3, 9, _, _, _ => zorth_3_9 n
  | 3, 10, _, _, _ => zorth_3_10 n
  | 3, 11, _, _, _ => zorth_3_11 n
  | 3, 12, _, _, _ => zorth_3_12 n
  | 3, 13, _, _, _ => zorth_3_13 n
  | 3, 14, _, _, _ => zorth_3_14 n
  | 3, 15, _, _, _ => zorth_3_15 n
  | 4, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_4 n)
  | 4, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_4 n)
  | 4, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_4 n)
  | 4, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_4 n)
  | 4, 4, _, _, h => absurd rfl h
  | 4, 5, _, _, _ => zorth_4_5 n
  | 4, 6, _, _, _ => zorth_4_6 n
  | 4, 7, _, _, _ => zorth_4_7 n
  | 4, 8, _, _, _ => zorth_4_8 n
  | 4, 9, _, _, _ => zorth_4_9 n
  | 4, 10, _, _, _ => zorth_4_10 n
  | 4, 11, _, _, _ => zorth_4_11 n
  | 4, 12, _, _, _ => zorth_4_12 n
  | 4, 13, _, _, _ => zorth_4_13 n
  | 4, 14, _, _, _ => zorth_4_14 n
  | 4, 15, _, _, _ => zorth_4_15 n
  | 5, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_5 n)
  | 5, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_5 n)
  | 5, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_5 n)
  | 5, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_5 n)
  | 5, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_5 n)
  | 5, 5, _, _, h => absurd rfl h
  | 5, 6, _, _, _ => zorth_5_6 n
  | 5, 7, _, _, _ => zorth_5_7 n
  | 5, 8, _, _, _ => zorth_5_8 n
  | 5, 9, _, _, _ => zorth_5_9 n
  | 5, 10, _, _, _ => zorth_5_10 n
  | 5, 11, _, _, _ => zorth_5_11 n
  | 5, 12, _, _, _ => zorth_5_12 n
  | 5, 13, _, _, _ => zorth_5_13 n
  | 5, 14, _, _, _ => zorth_5_14 n
  | 5, 15, _, _, _ => zorth_5_15 n
  | 6, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_6 n)
  | 6, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_6 n)
  | 6, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_6 n)
  | 6, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_6 n)
  | 6, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_6 n)
  | 6, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_6 n)
  | 6, 6, _, _, h => absurd rfl h
  | 6, 7, _, _, _ => zorth_6_7 n
  | 6, 8, _, _, _ => zorth_6_8 n
  | 6, 9, _, _, _ => zorth_6_9 n
  | 6, 10, _, _, _ => zorth_6_10 n
  | 6, 11, _, _, _ => zorth_6_11 n
  | 6, 12, _, _, _ => zorth_6_12 n
  | 6, 13, _, _, _ => zorth_6_13 n
  | 6, 14, _, _, _ => zorth_6_14 n
  | 6, 15, _, _, _ => zorth_6_15 n
  | 7, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_7 n)
  | 7, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_7 n)
  | 7, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_7 n)
  | 7, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_7 n)
  | 7, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_7 n)
  | 7, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_7 n)
  | 7, 6, _, _, _ => (dot_comm' _ _).trans (zorth_6_7 n)
  | 7, 7, _, _, h => absurd rfl h
  | 7, 8, _, _, _ => zorth_7_8 n
  | 7, 9, _, _, _ => zorth_7_9 n
  | 7, 10, _, _, _ => zorth_7_10 n
  | 7, 11, _, _, _ => zorth_7_11 n
  | 7, 12, _, _, _ => zorth_7_12 n
  | 7, 13, _, _, _ => zorth_7_13 n
  | 7, 14, _, _, _ => zorth_7_14 n
  | 7, 15, _, _, _ => zorth_7_15 n
  | 8, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_8 n)
  | 8, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_8 n)
  | 8, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_8 n)
  | 8, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_8 n)
  | 8, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_8 n)
  | 8, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_8 n)
  | 8, 6, _, _, _ => (dot_comm' _ _).trans (zorth_6_8 n)
  | 8, 7, _, _, _ => (dot_comm' _ _).trans (zorth_7_8 n)
  | 8, 8, _, _, h => absurd rfl h
  | 8, 9, _, _, _ => zorth_8_9 n
  | 8, 10, _, _, _ => zorth_8_10 n
  | 8, 11, _, _, _ => zorth_8_11 n
  | 8, 12, _, _, _ => zorth_8_12 n
  | 8, 13, _, _, _ => zorth_8_13 n
  | 8, 14, _, _, _ => zorth_8_14 n
  | 8, 15, _, _, _ => zorth_8_15 n
  | 9, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_9 n)
  | 9, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_9 n)
  | 9, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_9 n)
  | 9, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_9 n)
  | 9, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_9 n)
  | 9, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_9 n)
  | 9, 6, _, _, _ => (dot_comm' _ _).trans (zorth_6_9 n)
  | 9, 7, _, _, _ => (dot_comm' _ _).trans (zorth_7_9 n)
  | 9, 8, _, _, _ => (dot_comm' _ _).trans (zorth_8_9 n)
  | 9, 9, _, _, h => absurd rfl h
  | 9, 10, _, _, _ => zorth_9_10 n
  | 9, 11, _, _, _ => zorth_9_11 n
  | 9, 12, _, _, _ => zorth_9_12 n
  | 9, 13, _, _, _ => zorth_9_13 n
  | 9, 14, _, _, _ => zorth_9_14 n
  | 9, 15, _, _, _ => zorth_9_15 n
  | 10, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_10 n)
  | 10, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_10 n)
  | 10, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_10 n)
  | 10, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_10 n)
  | 10, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_10 n)
  | 10, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_10 n)
  | 10, 6, _, _, _ => (dot_comm' _ _).trans (zorth_6_10 n)
  | 10, 7, _, _, _ => (dot_comm' _ _).trans (zorth_7_10 n)
  | 10, 8, _, _, _ => (dot_comm' _ _).trans (zorth_8_10 n)
  | 10, 9, _, _, _ => (dot_comm' _ _).trans (zorth_9_10 n)
  | 10, 10, _, _, h => absurd rfl h
  | 10, 11, _, _, _ => zorth_10_11 n
  | 10, 12, _, _, _ => zorth_10_12 n
  | 10, 13, _, _, _ => zorth_10_13 n
  | 10, 14, _, _, _ => zorth_10_14 n
  | 10, 15, _, _, _ => zorth_10_15 n
  | 11, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_11 n)
  | 11, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_11 n)
  | 11, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_11 n)
  | 11, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_11 n)
  | 11, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_11 n)
  | 11, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_11 n)
  | 11, 6, _, _, _ => (dot_comm' _ _).trans (zorth_6_11 n)
  | 11, 7, _, _, _ => (dot_comm' _ _).trans (zorth_7_11 n)
  | 11, 8, _, _, _ => (dot_comm' _ _).trans (zorth_8_11 n)
  | 11, 9, _, _, _ => (dot_comm' _ _).trans (zorth_9_11 n)
  | 11, 10, _, _, _ => (dot_comm' _ _).trans (zorth_10_11 n)
  | 11, 11, _, _, h => absurd rfl h
  | 11, 12, _, _, _ => zorth_11_12 n
  | 11, 13, _, _, _ => zorth_11_13 n
  | 11, 14, _, _, _ => zorth_11_14 n
  | 11, 15, _, _, _ => zorth_11_15 n
  | 12, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_12 n)
  | 12, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_12 n)
  | 12, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_12 n)
  | 12, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_12 n)
  | 12, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_12 n)
  | 12, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_12 n)
  | 12, 6, _, _, _ => (dot_comm' _ _).trans (zorth_6_12 n)
  | 12, 7, _, _, _ => (dot_comm' _ _).trans (zorth_7_12 n)
  | 12, 8, _, _, _ => (dot_comm' _ _).trans (zorth_8_12 n)
  | 12, 9, _, _, _ => (dot_comm' _ _).trans (zorth_9_12 n)
  | 12, 10, _, _, _ => (dot_comm' _ _).trans (zorth_10_12 n)
  | 12, 11, _, _, _ => (dot_comm' _ _).trans (zorth_11_12 n)
  | 12, 12, _, _, h => absurd rfl h
  | 12, 13, _, _, _ => zorth_12_13 n
  | 12, 14, _, _, _ => zorth_12_14 n
  | 12, 15, _, _, _ => zorth_12_15 n
  | 13, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_13 n)
  | 13, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_13 n)
  | 13, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_13 n)
  | 13, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_13 n)
  | 13, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_13 n)
  | 13, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_13 n)
  | 13, 6, _, _, _ => (dot_comm' _ _).trans (zorth_6_13 n)
  | 13, 7, _, _, _ => (dot_comm' _ _).trans (zorth_7_13 n)
  | 13, 8, _, _, _ => (dot_comm' _ _).trans (zorth_8_13 n)
  | 13, 9, _, _, _ => (dot_comm' _ _).trans (zorth_9_13 n)
  | 13, 10, _, _, _ => (dot_comm' _ _).trans (zorth_10_13 n)
  | 13, 11, _, _, _ => (dot_comm' _ _).trans (zorth_11_13 n)
  | 13, 12, _, _, _ => (dot_comm' _ _).trans (zorth_12_13 n)
  | 13, 13, _, _, h => absurd rfl h
  | 13, 14, _, _, _ => zorth_13_14 n
  | 13, 15, _, _, _ => zorth_13_15 n
  | 14, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_14 n)
  | 14, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_14 n)
  | 14, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_14 n)
  | 14, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_14 n)
  | 14, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_14 n)
  | 14, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_14 n)
  | 14, 6, _, _, _ => (dot_comm' _ _).trans (zorth_6_14 n)
  | 14, 7, _, _, _ => (dot_comm' _ _).trans (zorth_7_14 n)
  | 14, 8, _, _, _ => (dot_comm' _ _).trans (zorth_8_14 n)
  | 14, 9, _, _, _ => (dot_comm' _ _).trans (zorth_9_14 n)
  | 14, 10, _, _, _ => (dot_comm' _ _).trans (zorth_10_14 n)
  | 14, 11, _, _, _ => (dot_comm' _ _).trans (zorth_11_14 n)
  | 14, 12, _, _, _ => (dot_comm' _ _).trans (zorth_12_14 n)
  | 14, 13, _, _, _ => (dot_comm' _ _).trans (zorth_13_14 n)
  | 14, 14, _, _, h => absurd rfl h
  | 14, 15, _, _, _ => zorth_14_15 n
  | 15, 0, _, _, _ => (dot_comm' _ _).trans (zorth_0_15 n)
  | 15, 1, _, _, _ => (dot_comm' _ _).trans (zorth_1_15 n)
  | 15, 2, _, _, _ => (dot_comm' _ _).trans (zorth_2_15 n)
  | 15, 3, _, _, _ => (dot_comm' _ _).trans (zorth_3_15 n)
  | 15, 4, _, _, _ => (dot_comm' _ _).trans (zorth_4_15 n)
  | 15, 5, _, _, _ => (dot_comm' _ _).trans (zorth_5_15 n)
  | 15, 6, _, _, _ => (dot_comm' _ _).trans (zorth_6_15 n)
  | 15, 7, _, _, _ => (dot_comm' _ _).trans (zorth_7_15 n)
  | 15, 8, _, _, _ => (dot_comm' _ _).trans (zorth_8_15 n)
  | 15, 9, _, _, _ => (dot_comm' _ _).trans (zorth_9_15 n)
  | 15, 10, _, _, _ => (dot_comm' _ _).trans (zorth_10_15 n)
  | 15, 11, _, _, _ => (dot_comm' _ _).trans (zorth_11_15 n)
  | 15, 12, _, _, _ => (dot_comm' _ _).trans (zorth_12_15 n)
  | 15, 13, _, _, _ => (dot_comm' _ _).trans (zorth_13_15 n)
  | 15, 14, _, _, _ => (dot_comm' _ _).trans (zorth_14_15 n)
  | 15, 15, _, _, h => absurd rfl h
  | i + 16, _, h, _, _ => absurd h (by omega)
  | _, j + 16, _, h, _ => absurd h (by omega)

/-- Keeping the first `k` entries of every row does not change column `j < k`. -/
theorem col_map_take (rows : List (List Int)) (k j : Nat) (hj : j < k) :
    col (rows.map (List.take k)) j = col rows j := by
  simp only [col, List.map_map]
  apply List.map_congr_left
  intro r _
  simp [List.getD_eq_getElem?_getD, hj]

/-- From an `n`-run design with `k ≤ 16` columns to an `(n+32)`-run design with `k` columns. -/
def stack32k (k n : Nat) (rows : List (List Int)) : List (List Int) :=
  rows ++ (blockZ (outer n) ++ blockZn (outer n)).map (List.take k)

/-- **Stacking up to sixteen columns.** An orthogonal Latin hypercube with `n` runs and `k ≤ 16`
columns gives one with `n + 32` runs and `k` columns. -/
theorem stack32_le16 (k n : Nat) (hk : k ≤ 16) (rows : List (List Int)) (h : IsOLH n k rows) :
    IsOLH (n + 32) k (stack32k k n rows) := by
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [stack32k, blockZ, blockZn, hlen]
  · intro r hr
    simp only [stack32k, List.mem_append, List.mem_map] at hr
    rcases hr with hr | ⟨r', hr', rfl⟩
    · exact hrow r hr
    · have h16 : r'.length = 16 := by
        rcases hr' with hr' | hr'
        · simp [blockZ] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · simp [blockZn] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp [List.length_take, h16]; omega
  · intro j hj
    unfold stack32k
    rw [col_append, col_map_take _ k j hj]
    exact ((hperm j hj).append (zblock_perm (outer n) j (by omega))).trans (levels_perm16 n).symm
  · intro i hi j hj hij
    unfold stack32k
    rw [col_append rows _ i, col_append rows _ j, col_map_take _ k i hi, col_map_take _ k j hj,
      dot_append _ _ _ _ (by simp [col]),
      horth i hi j hj hij, zblock_orth n i j (by omega) (by omega) hij]
    rfl

/-- If `k ≤ 16` columns are possible with `n` runs, they are possible with `n + 32` runs. -/
theorem exists_add32_le16 {k n : Nat} (hk : k ≤ 16) (h : ∃ D : List (List Int), IsOLH n k D) :
    ∃ D : List (List Int), IsOLH (n + 32) k D :=
  let ⟨D, hD⟩ := h
  ⟨stack32k k n D, stack32_le16 k n hk D hD⟩

/-- Hence for `n0 + 32 t` runs, for every `t`. -/
theorem exists_family_le16 (k n0 : Nat) (hk : k ≤ 16) (h : ∃ D : List (List Int), IsOLH n0 k D) :
    ∀ t : Nat, ∃ D : List (List Int), IsOLH (n0 + 32 * t) k D
  | 0 => h
  | t + 1 => by
      have ih := exists_add32_le16 hk (exists_family_le16 k n0 hk h t)
      have e : n0 + 32 * (t + 1) = n0 + 32 * t + 32 := by omega
      rw [e]; exact ih

#print axioms stack32_le16
#print axioms exists_family_le16

end OLH
