import Theorem5.Groups

/-!
Definitions for the distance checks of the designs with `n - 4` columns (`Designs/Distances/NMinusFour.lean`).
Core Lean only.
-/

namespace OLH

/-- Row `i` is at squared distance `d1` or `d2` from every other row. -/
def rowTwoDist (rows : List (List Int)) (d1 d2 : Int) (i : Nat) : Bool :=
  (List.range rows.length).all fun j =>
    i == j || (let d := sqdist (rows.getD i []) (rows.getD j []); d == d1 || d == d2)

/-- Some two different rows are at squared distance `d`. -/
def hasDist (rows : List (List Int)) (d : Int) : Bool :=
  (List.range rows.length).any fun i =>
    (List.range rows.length).any fun j =>
      i != j && sqdist (rows.getD i []) (rows.getD j []) == d

theorem block_cover (P : Nat → Prop) (lo len : Nat) (h : ∀ t, t < len → P (lo + t)) :
    ∀ i, lo ≤ i → i < lo + len → P i := by
  intro i h1 h2
  have h3 := h (i - lo) (by omega)
  have e : lo + (i - lo) = i := by omega
  rw [e] at h3
  exact h3

end OLH
