/-!
Orthogonal Latin hypercubes with 8 columns.

* Explicit designs with 11, 12, 13, 15, 19, 20 and 21 runs.
* `stack16_isOLH`: from 8 columns with `n` runs to 8 columns with `n + 16` runs.
* `exists_olh_8`: for every `n ≥ 11` with `n % 4 ≠ 2` there is an orthogonal Latin hypercube with
  `n` runs and 8 columns.

A design is a list of rows.  Entries are twice the usual centred levels, so everything is an
integer: a column of an `n`-run Latin hypercube must be a rearrangement of
`-(n-1), -(n-3), ..., n-3, n-1`.  `isOLH n k D = true` says: `D` has `n` rows of length `k`,
every column is such a rearrangement, and any two different columns have inner product `0`.
`IsOLH n k D` says the same as a proposition.

Needs only core Lean 4 (no Mathlib).  Checked with Lean 4.24.0: `lean OLH.lean` finishes with no
errors.  Every explicit design is checked by kernel computation (`decide +kernel`); no
`native_decide`, no `sorry`.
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

/-- `c` has length `n` and uses every level exactly once. -/
def isLevelPerm (n : Nat) (c : List Int) : Bool :=
  c.length == n && (levels n).all (fun v => c.count v == 1)

/-- `rows` is an orthogonal Latin hypercube with `n` runs and `k` columns. -/
def isOLH (n k : Nat) (rows : List (List Int)) : Bool :=
  rows.length == n
  && rows.all (fun r => r.length == k)
  && (List.range k).all (fun j => isLevelPerm n (col rows j))
  && (List.range k).all (fun i => (List.range k).all (fun j =>
        i == j || dot (col rows i) (col rows j) == 0))

def d11 : List (List Int) := [
  [-10, -6, -10, 6, 2, 2, 2, 10],
  [-8, -2, 10, -6, -4, -4, 8, 0],
  [-6, 8, -2, -2, -6, 8, -8, -8],
  [-4, 10, 6, -4, 6, -2, -2, 8],
  [-2, 6, -6, 8, 4, -6, 4, -10],
  [0, -10, 4, 0, 0, 10, -6, -2],
  [2, -8, -4, -10, 8, -8, -4, -6],
  [4, -4, 8, 10, -2, 0, 6, -4],
  [6, 0, 0, 4, -10, -10, -10, 6],
  [8, 2, -8, -8, -8, 4, 10, 2],
  [10, 4, 2, 2, 10, 6, 0, 4]
]

/-- There is an orthogonal Latin hypercube with 11 runs and 8 columns. -/
theorem olh_11_8 : isOLH 11 8 d11 = true := by decide +kernel

def d12 : List (List Int) := [
  [-11, -9, 9, 1, -11, 5, 1, -3],
  [-9, 11, -11, -3, 3, 1, 7, -1],
  [-7, 1, 5, 5, 9, -5, -11, 11],
  [-5, 5, 1, -5, -7, 7, 3, 5],
  [-3, -11, -3, -1, 11, -3, 11, 3],
  [-1, -7, -9, 9, -3, -7, -5, -11],
  [1, 3, 7, -9, 5, -1, -9, -5],
  [3, 7, -7, 7, -5, 3, -7, 1],
  [5, 9, 11, 3, -1, -11, 9, -7],
  [7, -3, -1, -7, 7, 11, -3, -9],
  [9, -5, -5, -11, -9, -9, -1, 9],
  [11, -1, 3, 11, 1, 9, 5, 7]
]

/-- There is an orthogonal Latin hypercube with 12 runs and 8 columns. -/
theorem olh_12_8 : isOLH 12 8 d12 = true := by decide +kernel

def d13 : List (List Int) := [
  [-12, 12, -4, -4, -4, 12, 4, 8],
  [-10, -4, 4, -10, 12, 0, 8, -8],
  [-8, 0, 12, 10, -2, -6, 0, 4],
  [-6, 2, -2, 8, -8, -12, 2, -10],
  [-4, -12, -10, -8, 2, -8, -10, 12],
  [-2, 4, -8, 6, 4, 10, -8, -6],
  [0, -8, 2, 12, 10, 4, -4, 0],
  [2, -10, 0, -6, -12, 2, 12, -2],
  [4, 8, 8, -2, -6, -4, -6, 10],
  [6, 6, 6, -12, 0, -2, -12, -12],
  [8, -6, -6, 4, -10, 8, -2, -4],
  [10, 10, -12, 2, 8, -10, 10, 2],
  [12, -2, 10, 0, 6, 6, 6, 6]
]

/-- There is an orthogonal Latin hypercube with 13 runs and 8 columns. -/
theorem olh_13_8 : isOLH 13 8 d13 = true := by decide +kernel

def d15 : List (List Int) := [
  [-14, -8, 6, 6, 8, -10, -2, 4],
  [-12, -12, -2, -6, -2, 14, -10, -12],
  [-10, 12, -4, 4, -14, 10, 8, 10],
  [-8, -6, -12, 14, 6, -12, 6, -6],
  [-6, 8, 12, -10, 14, 2, 14, 6],
  [-4, 2, -8, -14, -6, 0, 0, -10],
  [-2, 10, -14, -4, 2, -2, -14, 14],
  [0, 4, 8, 0, -8, -14, -4, 2],
  [2, 6, 14, 8, 10, 12, -12, -4],
  [4, -4, 2, 12, -10, 8, 12, -2],
  [6, -2, 4, -12, -4, -6, 10, -8],
  [8, -14, 10, -2, -12, -4, -8, 12],
  [10, 14, 0, 2, 0, -8, -6, -14],
  [12, -10, -10, -8, 12, 4, 4, 8],
  [14, 0, -6, 10, 4, 6, 2, 0]
]

/-- There is an orthogonal Latin hypercube with 15 runs and 8 columns. -/
theorem olh_15_8 : isOLH 15 8 d15 = true := by decide +kernel

/-! ## The same four results stated without the Boolean checker

`IsOLH n k D` spells the definition out as a proposition: `D` has `n` rows, each of length `k`;
every column is a permutation (`List.Perm`) of the levels; and distinct columns are orthogonal. -/

/-- Orthogonal Latin hypercube with `n` runs and `k` columns, as a proposition. -/
def IsOLH (n k : Nat) (rows : List (List Int)) : Prop :=
  rows.length = n
  ∧ (∀ r ∈ rows, r.length = k)
  ∧ (∀ j, j < k → (col rows j).Perm (levels n))
  ∧ (∀ i, i < k → ∀ j, j < k → i ≠ j → dot (col rows i) (col rows j) = 0)

/-- The levels written out, as a sanity check on the definition. -/
example : levels 12 = [-11, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9, 11] := by decide +kernel
example : levels 13 = [-12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12] := by decide +kernel

/-- An orthogonal Latin hypercube with 11 runs and 8 columns exists. -/
theorem exists_olh_11_8 : ∃ D : List (List Int), IsOLH 11 8 D :=
  ⟨d11, by unfold IsOLH; decide +kernel⟩

/-- An orthogonal Latin hypercube with 12 runs and 8 columns exists. -/
theorem exists_olh_12_8 : ∃ D : List (List Int), IsOLH 12 8 D :=
  ⟨d12, by unfold IsOLH; decide +kernel⟩

/-- An orthogonal Latin hypercube with 13 runs and 8 columns exists. -/
theorem exists_olh_13_8 : ∃ D : List (List Int), IsOLH 13 8 D :=
  ⟨d13, by unfold IsOLH; decide +kernel⟩

/-- An orthogonal Latin hypercube with 15 runs and 8 columns exists. -/
theorem exists_olh_15_8 : ∃ D : List (List Int), IsOLH 15 8 D :=
  ⟨d15, by unfold IsOLH; decide +kernel⟩

/-! ## The checker is not vacuous: spoiling one design makes it fail -/

/-- `d12` with the first two entries of its second column exchanged. -/
def d12bad : List (List Int) :=
  match d12 with
  | (a :: x :: r1) :: (b :: y :: r2) :: rest => (a :: y :: r1) :: (b :: x :: r2) :: rest
  | other => other

example : isOLH 12 8 d12bad = false := by decide +kernel
example : isOLH 12 9 d12 = false := by decide +kernel
example : isOLH 13 8 d12 = false := by decide +kernel


/-! ## Adding 16 runs (the second stacking method of Lin, Bingham, Sitter and Tang, 2010) -/

/-- The eight new positive levels (doubled) when going from `n` to `n + 16` runs: `n+1, n+3, ..., n+15`. -/
def outer (n : Nat) (i : Nat) : Int := (n : Int) + 1 + 2 * (i : Int)

/-- The 8 × 8 orthogonal design of Table 2 of Lin, Bingham, Sitter and Tang (2010). -/
def blockX (x : Nat → Int) : List (List Int) := [
  [x 0, -x 1, -x 3, -x 2, -x 7, x 6, x 4, x 5],
  [x 1, x 0, -x 2, x 3, -x 6, -x 7, -x 5, x 4],
  [x 2, -x 3, x 1, x 0, -x 5, -x 4, x 6, -x 7],
  [x 3, x 2, x 0, -x 1, -x 4, x 5, -x 7, -x 6],
  [x 4, -x 5, -x 7, x 6, x 3, x 2, -x 0, -x 1],
  [x 5, x 4, -x 6, -x 7, x 2, -x 3, x 1, -x 0],
  [x 6, -x 7, x 5, -x 4, x 1, -x 0, -x 2, x 3],
  [x 7, x 6, x 4, x 5, x 0, x 1, x 3, x 2]]

/-- Its negative, written out. -/
def blockXn (x : Nat → Int) : List (List Int) := [
  [-x 0, x 1, x 3, x 2, x 7, -x 6, -x 4, -x 5],
  [-x 1, -x 0, x 2, -x 3, x 6, x 7, x 5, -x 4],
  [-x 2, x 3, -x 1, -x 0, x 5, x 4, -x 6, x 7],
  [-x 3, -x 2, -x 0, x 1, x 4, -x 5, x 7, x 6],
  [-x 4, x 5, x 7, -x 6, -x 3, -x 2, x 0, x 1],
  [-x 5, -x 4, x 6, x 7, -x 2, x 3, -x 1, x 0],
  [-x 6, x 7, -x 5, x 4, -x 1, x 0, x 2, -x 3],
  [-x 7, -x 6, -x 4, -x 5, -x 0, -x 1, -x 3, -x 2]]

/-- From an `n`-run design with 8 columns to an `(n+16)`-run design with 8 columns. -/
def stack16 (n : Nat) (rows : List (List Int)) : List (List Int) :=
  rows ++ (blockX (outer n) ++ blockXn (outer n))

/-- `x k` for `k < 8` and `-x (k-8)` for `8 ≤ k < 16`: the sixteen new levels, indexed. -/
def sg (x : Nat → Int) (k : Nat) : Int := if k < 8 then x k else -x (k - 8)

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

theorem blockcol_0 (x : Nat → Int) :
    col (blockX x ++ blockXn x) 0 = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).map (sg x) := by rfl

theorem blockcol_1 (x : Nat → Int) :
    col (blockX x ++ blockXn x) 1 = ([9, 0, 11, 2, 13, 4, 15, 6, 1, 8, 3, 10, 5, 12, 7, 14] : List Nat).map (sg x) := by rfl

theorem blockcol_2 (x : Nat → Int) :
    col (blockX x ++ blockXn x) 2 = ([11, 10, 1, 0, 15, 14, 5, 4, 3, 2, 9, 8, 7, 6, 13, 12] : List Nat).map (sg x) := by rfl

theorem blockcol_3 (x : Nat → Int) :
    col (blockX x ++ blockXn x) 3 = ([10, 3, 0, 9, 6, 15, 12, 5, 2, 11, 8, 1, 14, 7, 4, 13] : List Nat).map (sg x) := by rfl

theorem blockcol_4 (x : Nat → Int) :
    col (blockX x ++ blockXn x) 4 = ([15, 14, 13, 12, 3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8] : List Nat).map (sg x) := by rfl

theorem blockcol_5 (x : Nat → Int) :
    col (blockX x ++ blockXn x) 5 = ([6, 15, 12, 5, 2, 11, 8, 1, 14, 7, 4, 13, 10, 3, 0, 9] : List Nat).map (sg x) := by rfl

theorem blockcol_6 (x : Nat → Int) :
    col (blockX x ++ blockXn x) 6 = ([4, 13, 6, 15, 8, 1, 10, 3, 12, 5, 14, 7, 0, 9, 2, 11] : List Nat).map (sg x) := by rfl

theorem blockcol_7 (x : Nat → Int) :
    col (blockX x ++ blockXn x) 7 = ([5, 4, 15, 14, 9, 8, 3, 2, 13, 12, 7, 6, 1, 0, 11, 10] : List Nat).map (sg x) := by rfl


theorem block_perm (x : Nat → Int) (j : Nat) (hj : j < 8) :
    (col (blockX x ++ blockXn x) j).Perm ((List.range 16).map (sg x)) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [blockcol_0]; exact List.Perm.map _ (by decide)
  · rw [blockcol_1]; exact List.Perm.map _ (by decide)
  · rw [blockcol_2]; exact List.Perm.map _ (by decide)
  · rw [blockcol_3]; exact List.Perm.map _ (by decide)
  · rw [blockcol_4]; exact List.Perm.map _ (by decide)
  · rw [blockcol_5]; exact List.Perm.map _ (by decide)
  · rw [blockcol_6]; exact List.Perm.map _ (by decide)
  · rw [blockcol_7]; exact List.Perm.map _ (by decide)

theorem orth_0_1 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 0) (col (blockX x ++ blockXn x) 1) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_0_2 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 0) (col (blockX x ++ blockXn x) 2) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_0_3 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 0) (col (blockX x ++ blockXn x) 3) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_0_4 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 0) (col (blockX x ++ blockXn x) 4) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_0_5 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 0) (col (blockX x ++ blockXn x) 5) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_0_6 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 0) (col (blockX x ++ blockXn x) 6) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_0_7 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 0) (col (blockX x ++ blockXn x) 7) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_1_0 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 1) (col (blockX x ++ blockXn x) 0) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_1_2 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 1) (col (blockX x ++ blockXn x) 2) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_1_3 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 1) (col (blockX x ++ blockXn x) 3) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_1_4 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 1) (col (blockX x ++ blockXn x) 4) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_1_5 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 1) (col (blockX x ++ blockXn x) 5) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_1_6 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 1) (col (blockX x ++ blockXn x) 6) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_1_7 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 1) (col (blockX x ++ blockXn x) 7) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_2_0 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 2) (col (blockX x ++ blockXn x) 0) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_2_1 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 2) (col (blockX x ++ blockXn x) 1) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_2_3 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 2) (col (blockX x ++ blockXn x) 3) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_2_4 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 2) (col (blockX x ++ blockXn x) 4) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_2_5 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 2) (col (blockX x ++ blockXn x) 5) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_2_6 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 2) (col (blockX x ++ blockXn x) 6) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_2_7 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 2) (col (blockX x ++ blockXn x) 7) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_3_0 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 3) (col (blockX x ++ blockXn x) 0) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_3_1 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 3) (col (blockX x ++ blockXn x) 1) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_3_2 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 3) (col (blockX x ++ blockXn x) 2) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_3_4 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 3) (col (blockX x ++ blockXn x) 4) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_3_5 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 3) (col (blockX x ++ blockXn x) 5) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_3_6 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 3) (col (blockX x ++ blockXn x) 6) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_3_7 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 3) (col (blockX x ++ blockXn x) 7) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_4_0 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 4) (col (blockX x ++ blockXn x) 0) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_4_1 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 4) (col (blockX x ++ blockXn x) 1) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_4_2 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 4) (col (blockX x ++ blockXn x) 2) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_4_3 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 4) (col (blockX x ++ blockXn x) 3) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_4_5 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 4) (col (blockX x ++ blockXn x) 5) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_4_6 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 4) (col (blockX x ++ blockXn x) 6) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_4_7 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 4) (col (blockX x ++ blockXn x) 7) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_5_0 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 5) (col (blockX x ++ blockXn x) 0) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_5_1 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 5) (col (blockX x ++ blockXn x) 1) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_5_2 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 5) (col (blockX x ++ blockXn x) 2) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_5_3 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 5) (col (blockX x ++ blockXn x) 3) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_5_4 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 5) (col (blockX x ++ blockXn x) 4) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_5_6 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 5) (col (blockX x ++ blockXn x) 6) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_5_7 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 5) (col (blockX x ++ blockXn x) 7) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_6_0 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 6) (col (blockX x ++ blockXn x) 0) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_6_1 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 6) (col (blockX x ++ blockXn x) 1) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_6_2 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 6) (col (blockX x ++ blockXn x) 2) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_6_3 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 6) (col (blockX x ++ blockXn x) 3) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_6_4 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 6) (col (blockX x ++ blockXn x) 4) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_6_5 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 6) (col (blockX x ++ blockXn x) 5) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_6_7 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 6) (col (blockX x ++ blockXn x) 7) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_7_0 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 7) (col (blockX x ++ blockXn x) 0) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_7_1 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 7) (col (blockX x ++ blockXn x) 1) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_7_2 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 7) (col (blockX x ++ blockXn x) 2) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_7_3 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 7) (col (blockX x ++ blockXn x) 3) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_7_4 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 7) (col (blockX x ++ blockXn x) 4) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_7_5 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 7) (col (blockX x ++ blockXn x) 5) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem orth_7_6 (x : Nat → Int) :
    dot (col (blockX x ++ blockXn x) 7) (col (blockX x ++ blockXn x) 6) = 0 := by
  simp [col, blockX, blockXn, dot]
  grind

theorem block_orth (x : Nat → Int) : ∀ (i j : Nat), i < 8 → j < 8 → i ≠ j →
    dot (col (blockX x ++ blockXn x) i) (col (blockX x ++ blockXn x) j) = 0
  | 0, 0, _, _, h => absurd rfl h
  | 0, 1, _, _, _ => orth_0_1 x
  | 0, 2, _, _, _ => orth_0_2 x
  | 0, 3, _, _, _ => orth_0_3 x
  | 0, 4, _, _, _ => orth_0_4 x
  | 0, 5, _, _, _ => orth_0_5 x
  | 0, 6, _, _, _ => orth_0_6 x
  | 0, 7, _, _, _ => orth_0_7 x
  | 1, 0, _, _, _ => orth_1_0 x
  | 1, 1, _, _, h => absurd rfl h
  | 1, 2, _, _, _ => orth_1_2 x
  | 1, 3, _, _, _ => orth_1_3 x
  | 1, 4, _, _, _ => orth_1_4 x
  | 1, 5, _, _, _ => orth_1_5 x
  | 1, 6, _, _, _ => orth_1_6 x
  | 1, 7, _, _, _ => orth_1_7 x
  | 2, 0, _, _, _ => orth_2_0 x
  | 2, 1, _, _, _ => orth_2_1 x
  | 2, 2, _, _, h => absurd rfl h
  | 2, 3, _, _, _ => orth_2_3 x
  | 2, 4, _, _, _ => orth_2_4 x
  | 2, 5, _, _, _ => orth_2_5 x
  | 2, 6, _, _, _ => orth_2_6 x
  | 2, 7, _, _, _ => orth_2_7 x
  | 3, 0, _, _, _ => orth_3_0 x
  | 3, 1, _, _, _ => orth_3_1 x
  | 3, 2, _, _, _ => orth_3_2 x
  | 3, 3, _, _, h => absurd rfl h
  | 3, 4, _, _, _ => orth_3_4 x
  | 3, 5, _, _, _ => orth_3_5 x
  | 3, 6, _, _, _ => orth_3_6 x
  | 3, 7, _, _, _ => orth_3_7 x
  | 4, 0, _, _, _ => orth_4_0 x
  | 4, 1, _, _, _ => orth_4_1 x
  | 4, 2, _, _, _ => orth_4_2 x
  | 4, 3, _, _, _ => orth_4_3 x
  | 4, 4, _, _, h => absurd rfl h
  | 4, 5, _, _, _ => orth_4_5 x
  | 4, 6, _, _, _ => orth_4_6 x
  | 4, 7, _, _, _ => orth_4_7 x
  | 5, 0, _, _, _ => orth_5_0 x
  | 5, 1, _, _, _ => orth_5_1 x
  | 5, 2, _, _, _ => orth_5_2 x
  | 5, 3, _, _, _ => orth_5_3 x
  | 5, 4, _, _, _ => orth_5_4 x
  | 5, 5, _, _, h => absurd rfl h
  | 5, 6, _, _, _ => orth_5_6 x
  | 5, 7, _, _, _ => orth_5_7 x
  | 6, 0, _, _, _ => orth_6_0 x
  | 6, 1, _, _, _ => orth_6_1 x
  | 6, 2, _, _, _ => orth_6_2 x
  | 6, 3, _, _, _ => orth_6_3 x
  | 6, 4, _, _, _ => orth_6_4 x
  | 6, 5, _, _, _ => orth_6_5 x
  | 6, 6, _, _, h => absurd rfl h
  | 6, 7, _, _, _ => orth_6_7 x
  | 7, 0, _, _, _ => orth_7_0 x
  | 7, 1, _, _, _ => orth_7_1 x
  | 7, 2, _, _, _ => orth_7_2 x
  | 7, 3, _, _, _ => orth_7_3 x
  | 7, 4, _, _, _ => orth_7_4 x
  | 7, 5, _, _, _ => orth_7_5 x
  | 7, 6, _, _, _ => orth_7_6 x
  | 7, 7, _, _, h => absurd rfl h
  | i + 8, _, h, _, _ => absurd h (by omega)
  | _, j + 8, _, h, _ => absurd h (by omega)

theorem outer_levels (n : Nat) :
    (List.range 16).map (sg (outer n)) =
      (List.range 8).map (outer n) ++ (List.range 8).map (fun k => -outer n k) := by
  rfl

theorem levels_split (n : Nat) :
    levels (n + 16) =
      (List.range 8).map (fun k => -outer n (7 - k)) ++ (levels n ++ (List.range 8).map (outer n)) := by
  have e : n + 16 = 8 + (n + 8) := by omega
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

theorem levels_perm (n : Nat) :
    (levels (n + 16)).Perm (levels n ++ (List.range 16).map (sg (outer n))) := by
  rw [levels_split, outer_levels]
  have hA : ((List.range 8).map (fun k => -outer n (7 - k))).Perm
      ((List.range 8).map (fun k => -outer n k)) := by
    have e : (List.range 8).map (fun k => -outer n (7 - k)) =
        ([7, 6, 5, 4, 3, 2, 1, 0] : List Nat).map (fun k => -outer n k) := by rfl
    rw [e]
    exact List.Perm.map _ (by decide)
  refine List.perm_append_comm.trans ?_
  rw [List.append_assoc]
  exact (List.Perm.refl _).append ((List.Perm.refl _).append hA)

/-- **Stacking.** An orthogonal Latin hypercube with `n` runs and 8 columns gives one with `n + 16` runs. -/
theorem stack16_isOLH (n : Nat) (rows : List (List Int)) (h : IsOLH n 8 rows) :
    IsOLH (n + 16) 8 (stack16 n rows) := by
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [stack16, blockX, blockXn, hlen]
  · intro r hr
    simp only [stack16, List.mem_append] at hr
    rcases hr with hr | hr | hr
    · exact hrow r hr
    · simp [blockX] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp [blockXn] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro j hj
    unfold stack16
    rw [col_append]
    exact ((hperm j hj).append (block_perm (outer n) j hj)).trans (levels_perm n).symm
  · intro i hi j hj hij
    unfold stack16
    rw [col_append rows _ i, col_append rows _ j, dot_append _ _ _ _ (by simp [col]),
      horth i hi j hj hij, block_orth (outer n) i j hi hj hij]
    rfl

/-! ## Consequences

The base designs with 11, 12, 13 and 15 runs, together with `stack16_isOLH`, give eight orthogonal
columns for every run size congruent to 11, 12, 13 or 15 modulo 16.  Two further base designs,
obtained by putting two of the small designs on top of each other (23 = 11 + 12 and 25 = 13 + 12),
and the trivial designs with 0 and 1 runs, cover the residues 7, 9, 0 and 1 as well. -/

/-- If 8 columns are possible with `n` runs, they are possible with `n + 16` runs. -/
theorem exists_add16 {n : Nat} (h : ∃ D : List (List Int), IsOLH n 8 D) :
    ∃ D : List (List Int), IsOLH (n + 16) 8 D :=
  let ⟨D, hD⟩ := h
  ⟨stack16 n D, stack16_isOLH n D hD⟩

theorem exists_family (n0 : Nat) (h : ∃ D : List (List Int), IsOLH n0 8 D) :
    ∀ t : Nat, ∃ D : List (List Int), IsOLH (n0 + 16 * t) 8 D
  | 0 => h
  | t + 1 => by
      have ih := exists_add16 (exists_family n0 h t)
      have e : n0 + 16 * (t + 1) = n0 + 16 * t + 16 := by omega
      rw [e]; exact ih

def d23 : List (List Int) := [
  [-20, -12, -20, 12, 4, 4, 4, 20],
  [-16, -4, 20, -12, -8, -8, 16, 0],
  [-12, 16, -4, -4, -12, 16, -16, -16],
  [-8, 20, 12, -8, 12, -4, -4, 16],
  [-4, 12, -12, 16, 8, -12, 8, -20],
  [0, -20, 8, 0, 0, 20, -12, -4],
  [4, -16, -8, -20, 16, -16, -8, -12],
  [8, -8, 16, 20, -4, 0, 12, -8],
  [12, 0, 0, 8, -20, -20, -20, 12],
  [16, 4, -16, -16, -16, 8, 20, 4],
  [20, 8, 4, 4, 20, 12, 0, 8],
  [-22, -18, 18, 2, -22, 10, 2, -6],
  [-18, 22, -22, -6, 6, 2, 14, -2],
  [-14, 2, 10, 10, 18, -10, -22, 22],
  [-10, 10, 2, -10, -14, 14, 6, 10],
  [-6, -22, -6, -2, 22, -6, 22, 6],
  [-2, -14, -18, 18, -6, -14, -10, -22],
  [2, 6, 14, -18, 10, -2, -18, -10],
  [6, 14, -14, 14, -10, 6, -14, 2],
  [10, 18, 22, 6, -2, -22, 18, -14],
  [14, -6, -2, -14, 14, 22, -6, -18],
  [18, -10, -10, -22, -18, -18, -2, 18],
  [22, -2, 6, 22, 2, 18, 10, 14]
]

/-- 23 runs, 8 columns: the 11-run design on top of the 12-run design. -/
theorem exists_olh_23_8 : ∃ D : List (List Int), IsOLH 23 8 D :=
  ⟨d23, by unfold IsOLH; decide +kernel⟩

def d25 : List (List Int) := [
  [-24, 24, -8, -8, -8, 24, 8, 16],
  [-20, -8, 8, -20, 24, 0, 16, -16],
  [-16, 0, 24, 20, -4, -12, 0, 8],
  [-12, 4, -4, 16, -16, -24, 4, -20],
  [-8, -24, -20, -16, 4, -16, -20, 24],
  [-4, 8, -16, 12, 8, 20, -16, -12],
  [0, -16, 4, 24, 20, 8, -8, 0],
  [4, -20, 0, -12, -24, 4, 24, -4],
  [8, 16, 16, -4, -12, -8, -12, 20],
  [12, 12, 12, -24, 0, -4, -24, -24],
  [16, -12, -12, 8, -20, 16, -4, -8],
  [20, 20, -24, 4, 16, -20, 20, 4],
  [24, -4, 20, 0, 12, 12, 12, 12],
  [-22, -18, 18, 2, -22, 10, 2, -6],
  [-18, 22, -22, -6, 6, 2, 14, -2],
  [-14, 2, 10, 10, 18, -10, -22, 22],
  [-10, 10, 2, -10, -14, 14, 6, 10],
  [-6, -22, -6, -2, 22, -6, 22, 6],
  [-2, -14, -18, 18, -6, -14, -10, -22],
  [2, 6, 14, -18, 10, -2, -18, -10],
  [6, 14, -14, 14, -10, 6, -14, 2],
  [10, 18, 22, 6, -2, -22, 18, -14],
  [14, -6, -2, -14, 14, 22, -6, -18],
  [18, -10, -10, -22, -18, -18, -2, 18],
  [22, -2, 6, 22, 2, 18, 10, 14]
]

/-- 25 runs, 8 columns: the 13-run design on top of the 12-run design. -/
theorem exists_olh_25_8 : ∃ D : List (List Int), IsOLH 25 8 D :=
  ⟨d25, by unfold IsOLH; decide +kernel⟩

/-- The empty design and the single centre run are (degenerate) designs with 8 columns. -/
theorem exists_olh_0_8 : ∃ D : List (List Int), IsOLH 0 8 D :=
  ⟨[], by unfold IsOLH; decide +kernel⟩
theorem exists_olh_1_8 : ∃ D : List (List Int), IsOLH 1 8 D :=
  ⟨[[0, 0, 0, 0, 0, 0, 0, 0]], by unfold IsOLH; decide +kernel⟩

/-- **Infinite family.** For every run size `n` congruent to 11, 12, 13 or 15 modulo 16 there is an
orthogonal Latin hypercube with `n` runs and 8 columns. -/
theorem exists_olh_8_mod16 (n : Nat)
    (h : n % 16 = 11 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 15) :
    ∃ D : List (List Int), IsOLH n 8 D := by
  rcases h with h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 11 + 16 * t := ⟨n / 16, by omega⟩
    exact exists_family 11 exists_olh_11_8 t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 12 + 16 * t := ⟨n / 16, by omega⟩
    exact exists_family 12 exists_olh_12_8 t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 13 + 16 * t := ⟨n / 16, by omega⟩
    exact exists_family 13 exists_olh_13_8 t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 15 + 16 * t := ⟨n / 16, by omega⟩
    exact exists_family 15 exists_olh_15_8 t

/-- The same for the residues 0, 1, 7 and 9 (run sizes 16, 17, 23, 25 and so on). -/
theorem exists_olh_8_mod16' (n : Nat) (hn : 16 ≤ n)
    (h : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 7 ∨ n % 16 = 9) :
    ∃ D : List (List Int), IsOLH n 8 D := by
  rcases h with h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 0 + 16 * t := ⟨n / 16, by omega⟩
    exact exists_family 0 exists_olh_0_8 t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 1 + 16 * t := ⟨n / 16, by omega⟩
    exact exists_family 1 exists_olh_1_8 t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 23 + 16 * t := ⟨(n - 23) / 16, by omega⟩
    exact exists_family 23 exists_olh_23_8 t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 25 + 16 * t := ⟨(n - 25) / 16, by omega⟩
    exact exists_family 25 exists_olh_25_8 t

/-! ## 24 runs (residue 8)

The 24-run design comes from the 12-run design by the doubling construction of Lin, Bingham, Sitter
and Tang (2010, Theorem 3).  It is written out and checked directly. -/

def e24 : List (List Int) := [
  [1, 3, 21, 13, 1, 17, 13, 9],
  [-21, 23, 1, -15, 15, 13, 19, -13],
  [-19, -11, 17, 17, -3, 7, 1, 23],
  [-17, 17, -11, 7, 5, -5, 15, 17],
  [-15, -23, 9, -13, 23, 9, -1, 15],
  [-13, -19, -21, 21, -15, 5, 7, -23],
  [-11, -9, -5, -21, 17, -13, 3, 7],
  [-9, 19, -19, -5, -17, 15, -19, 13],
  [-7, 21, 23, -9, -13, -23, 21, -19],
  [-5, 9, 11, 5, -5, -1, -15, 3],
  [-3, -17, 7, 1, 3, -21, -13, -3],
  [-1, 11, -9, 23, 13, 21, -7, -5],
  [-23, -21, -3, -11, -23, -7, -11, -15],
  [3, -1, -23, 9, -9, -11, -5, 11],
  [5, 13, -7, -7, 21, -17, -23, -1],
  [7, -7, 13, -17, -19, 19, -9, -7],
  [9, 1, -15, 11, -1, -15, 23, -9],
  [11, 5, 3, -3, 9, -19, -17, 1],
  [13, 15, 19, 3, -7, 11, -21, -17],
  [15, -5, 5, 19, 7, -9, 5, -11],
  [17, -3, -1, 15, 11, 1, -3, 5],
  [19, -15, -13, -19, 19, 23, 9, -21],
  [21, 7, -17, -23, -21, 3, 11, 21],
  [23, -13, 15, -1, -11, -3, 17, 19]
]

/-- An orthogonal Latin hypercube with 24 runs and 8 columns exists (kernel-checked). -/
theorem exists_olh_24_8 : ∃ D : List (List Int), IsOLH 24 8 D :=
  ⟨e24, by unfold IsOLH; decide +kernel⟩

/-- Eight columns for every run size congruent to 8 modulo 16, from 24 runs on. -/
theorem exists_olh_8_mod16_8 (n : Nat) (hn : 24 ≤ n) (h : n % 16 = 8) :
    ∃ D : List (List Int), IsOLH n 8 D := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 24 + 16 * t := ⟨(n - 24) / 16, by omega⟩
  exact exists_family 24 exists_olh_24_8 t

/-! ## 19, 20 and 21 runs (residues 3, 4 and 5) -/

def d19 : List (List Int) := [
  [-18, 6, -18, 8, -10, -12, -2, 18],
  [-16, 16, 16, 4, -14, -4, 4, 12],
  [-14, 12, -14, -8, 10, 18, 10, -12],
  [-12, -12, 14, 10, -8, 16, -14, -2],
  [-10, 2, -10, 6, -2, -6, -6, -10],
  [-8, -14, 4, 2, 16, -8, -4, -18],
  [-6, -6, 12, 14, 12, -18, 8, -6],
  [-4, -4, -4, -4, 14, 14, -18, 14],
  [-2, -2, 0, -2, -12, 12, 6, -16],
  [0, 0, -2, -16, 6, 8, 14, 6],
  [2, -10, 2, -6, 8, -16, 16, 4],
  [4, -16, 10, -14, -16, 6, 18, 8],
  [6, 4, 6, -10, 18, 2, -10, 10],
  [8, 8, 8, -18, -4, -14, -16, 2],
  [10, 10, -8, -12, -6, -10, -8, -8],
  [12, -8, -6, 0, -18, -2, -12, -14],
  [14, 14, -12, 12, 2, 0, 12, -4],
  [16, -18, -16, 16, 0, 4, 0, 16],
  [18, 18, 18, 18, 4, 10, 2, 0]
]

/-- There is an orthogonal Latin hypercube with 19 runs and 8 columns. -/
theorem olh_19_8 : isOLH 19 8 d19 = true := by decide +kernel

def d20 : List (List Int) := [
  [-19, -1, -19, -5, -15, 19, 5, 3],
  [-17, 17, -11, 9, 5, -17, -19, 19],
  [-15, 15, 15, 3, -7, -19, 17, -15],
  [-13, -7, 3, 7, 9, 9, -7, 9],
  [-11, -17, 19, -9, 1, 5, 1, -5],
  [-9, -9, -17, 13, 13, 13, -5, -13],
  [-7, -5, 7, 1, -17, 7, -11, -11],
  [-5, -19, 5, -15, 19, -5, 11, 15],
  [-3, 3, -5, -3, -19, 1, 19, 13],
  [-1, 1, 13, 17, -3, -1, 3, -7],
  [1, 9, -1, -7, 17, -7, 7, -17],
  [3, -3, -3, -17, 11, -9, -15, -9],
  [5, 11, 17, -1, 7, 11, -1, 5],
  [7, 13, -7, 5, -1, -3, 9, 1],
  [9, 19, -9, -19, 3, 3, -9, -1],
  [11, -11, 11, 11, -11, -15, -17, 17],
  [13, -13, -13, -13, -9, -13, 13, 7],
  [15, -15, -15, 15, -5, -11, -3, -19],
  [17, 7, 9, -11, -13, 17, -13, -3],
  [19, 5, 1, 19, 15, 15, 15, 11]
]

/-- There is an orthogonal Latin hypercube with 20 runs and 8 columns. -/
theorem olh_20_8 : isOLH 20 8 d20 = true := by decide +kernel

def d21 : List (List Int) := [
  [-20, -8, -14, -6, 0, 0, 12, -18],
  [-18, -20, 18, 2, -2, 16, 14, -10],
  [-16, 16, 2, 16, 4, 4, -2, -4],
  [-14, 14, -20, -2, 14, -2, 4, 10],
  [-12, 12, -8, 12, 20, -6, 6, -8],
  [-10, 10, 16, -16, -18, 12, -6, 8],
  [-8, 8, 8, -8, -14, -8, 18, 16],
  [-6, -18, 6, 6, -10, -10, -4, 14],
  [-4, -14, 4, -20, 8, -4, -10, 4],
  [-2, -10, -12, 20, -16, -14, -18, -2],
  [0, -2, 0, 0, 2, -20, -8, 18],
  [2, 2, -2, -12, 18, 18, -16, 20],
  [4, 20, -4, -4, -20, 14, -14, -16],
  [6, -6, -6, 18, -4, 6, -12, 6],
  [8, -4, 20, 4, 6, -18, 8, -14],
  [10, 0, 10, -10, 12, -12, -20, -20],
  [12, -12, -10, -14, 10, 10, 0, -12],
  [14, 18, 12, 8, -6, 2, 2, -6],
  [16, -16, -16, 10, -8, 20, 10, 2],
  [18, 6, -18, -18, -12, -16, 20, 0],
  [20, 4, 14, 14, 16, 8, 16, 12]
]

/-- There is an orthogonal Latin hypercube with 21 runs and 8 columns. -/
theorem olh_21_8 : isOLH 21 8 d21 = true := by decide +kernel

theorem exists_olh_19_8 : ∃ D : List (List Int), IsOLH 19 8 D :=
  ⟨d19, by unfold IsOLH; decide +kernel⟩
theorem exists_olh_20_8 : ∃ D : List (List Int), IsOLH 20 8 D :=
  ⟨d20, by unfold IsOLH; decide +kernel⟩
theorem exists_olh_21_8 : ∃ D : List (List Int), IsOLH 21 8 D :=
  ⟨d21, by unfold IsOLH; decide +kernel⟩

/-- Eight columns for every run size congruent to 3, 4 or 5 modulo 16, from 19 runs on. -/
theorem exists_olh_8_mod16_345 (n : Nat) (hn : 19 ≤ n)
    (h : n % 16 = 3 ∨ n % 16 = 4 ∨ n % 16 = 5) :
    ∃ D : List (List Int), IsOLH n 8 D := by
  rcases h with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 19 + 16 * t := ⟨(n - 19) / 16, by omega⟩
    exact exists_family 19 exists_olh_19_8 t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 20 + 16 * t := ⟨(n - 20) / 16, by omega⟩
    exact exists_family 20 exists_olh_20_8 t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 21 + 16 * t := ⟨(n - 21) / 16, by omega⟩
    exact exists_family 21 exists_olh_21_8 t

/-! ## Main theorem -/

/-- **Eight columns for every admissible run size from 11.**  For every `n ≥ 11` that is not
congruent to 2 modulo 4 there is an orthogonal Latin hypercube with `n` runs and 8 columns.
(When `n` is congruent to 2 modulo 4, no two columns of a Latin hypercube are orthogonal.) -/
theorem exists_olh_8 (n : Nat) (hn : 11 ≤ n) (h : n % 4 ≠ 2) :
    ∃ D : List (List Int), IsOLH n 8 D := by
  have h16 : n % 16 = 0 ∨ n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 4 ∨ n % 16 = 5 ∨ n % 16 = 7
      ∨ n % 16 = 8 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 12 ∨ n % 16 = 13 ∨ n % 16 = 15 := by
    omega
  rcases h16 with h | h | h | h | h | h | h | h | h | h | h | h
  · exact exists_olh_8_mod16' n (by omega) (Or.inl h)
  · exact exists_olh_8_mod16' n (by omega) (Or.inr (Or.inl h))
  · exact exists_olh_8_mod16_345 n (by omega) (Or.inl h)
  · exact exists_olh_8_mod16_345 n (by omega) (Or.inr (Or.inl h))
  · exact exists_olh_8_mod16_345 n (by omega) (Or.inr (Or.inr h))
  · exact exists_olh_8_mod16' n (by omega) (Or.inr (Or.inr (Or.inl h)))
  · exact exists_olh_8_mod16_8 n (by omega) h
  · exact exists_olh_8_mod16' n (by omega) (Or.inr (Or.inr (Or.inr h)))
  · exact exists_olh_8_mod16 n (Or.inl h)
  · exact exists_olh_8_mod16 n (Or.inr (Or.inl h))
  · exact exists_olh_8_mod16 n (Or.inr (Or.inr (Or.inl h)))
  · exact exists_olh_8_mod16 n (Or.inr (Or.inr (Or.inr h)))

#print axioms olh_11_8
#print axioms olh_12_8
#print axioms olh_13_8
#print axioms olh_15_8
#print axioms olh_19_8
#print axioms olh_20_8
#print axioms olh_21_8
#print axioms exists_olh_11_8
#print axioms exists_olh_19_8
#print axioms exists_olh_20_8
#print axioms exists_olh_21_8
#print axioms exists_olh_24_8
#print axioms stack16_isOLH
#print axioms exists_olh_8_mod16
#print axioms exists_olh_8_mod16'
#print axioms exists_olh_8_mod16_8
#print axioms exists_olh_8_mod16_345
#print axioms exists_olh_8

end OLH
