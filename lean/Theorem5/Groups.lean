import OLH

/-!
# Classes of runs on which every column sums to zero

`GroupsOK rows lab n k g s`: the labels `lab` split the `n` rows of a design into `g` classes of `s`
rows, and every one of the `k` columns sums to zero on every class.  Core Lean only.
-/

namespace OLH

/-- Entrywise sum of two rows. -/
def addVec : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addVec as bs
  | _, _ => []

/-- The sum of the rows of class `c`, as a row. -/
def classVec (rows : List (List Int)) (lab : List Nat) (n k c : Nat) : List Int :=
  (List.range n).foldl (fun acc j => if lab.getD j 0 = c then addVec acc (rows.getD j []) else acc)
    (List.replicate k 0)

/-- The number of rows of class `c`. -/
def classSize (lab : List Nat) (n c : Nat) : Int :=
  ((List.range n).map (fun j => if lab.getD j 0 = c then (1 : Int) else 0)).sum

/-- `g` classes of `s` rows each, and every column sums to zero on every class. -/
def GroupsOK (rows : List (List Int)) (lab : List Nat) (n k g s : Nat) : Prop :=
  (∀ i, i < n → lab.getD i 0 < g) ∧ (∀ c, c < g → classSize lab n c = s) ∧
  (∀ c, c < g → classVec rows lab n k c = List.replicate k 0)

/-- Squared distance between two runs. -/
def sqdist (r s : List Int) : Int :=
  dot (List.zipWith (fun x y => x - y) r s) (List.zipWith (fun x y => x - y) r s)

/-- Every two different rows are at squared distance `d1` or `d2`. -/
def twoDist (rows : List (List Int)) (d1 d2 : Int) : Bool :=
  (List.range rows.length).all fun i =>
    (List.range rows.length).all fun j =>
      i == j || (sqdist (rows.getD i []) (rows.getD j []) == d1
                 || sqdist (rows.getD i []) (rows.getD j []) == d2)

end OLH
