/-!
Orthogonal Latin hypercubes with 11, 12, 13 and 15 runs and 8 columns each.

A design is a list of rows.  Entries are twice the usual centred levels, so everything is an
integer: a column of an `n`-run Latin hypercube must be a rearrangement of
`-(n-1), -(n-3), ..., n-3, n-1`.  `isOLH n k D = true` says: `D` has `n` rows of length `k`,
every column is such a rearrangement, and any two different columns have inner product `0`.

Needs only core Lean 4 (no Mathlib).  Checked with Lean 4.24.0: `lean OLH.lean` finishes with no
errors, and every proof is a kernel computation (`decide +kernel`).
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

#print axioms olh_11_8
#print axioms olh_12_8
#print axioms olh_13_8
#print axioms olh_15_8
#print axioms exists_olh_11_8
#print axioms exists_olh_12_8
#print axioms exists_olh_13_8
#print axioms exists_olh_15_8

end OLH
