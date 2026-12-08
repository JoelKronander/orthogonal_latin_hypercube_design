import OLH.Entries

/-!
# The runs as a shadow (Section 2)

Let `X` be an orthogonal Latin hypercube with `n` runs and `k` columns, in the integer scaling, and let
`G = X Xᵀ` be the matrix of the inner products of the runs.  Then `G · G = S · G` and every row of `G`
sums to zero (`shadow_of_simplex`).  So `G / S` is an orthogonal projection that annihilates the all-ones
vector: the runs are the orthogonal projection of the vertices of a regular simplex with `n` vertices
and squared edge `2S`, centred at the origin.
-/

open Finset

namespace OLH

open OLHDist

theorem shadow_of_simplex {n k : ℕ} {rows : List (List ℤ)} (h : IsOLH n k rows) :
    (∀ i j, ∑ m ∈ range n, (∑ l ∈ range k, ent rows i l * ent rows m l) *
        (∑ l ∈ range k, ent rows m l * ent rows j l)
      = colN n * ∑ l ∈ range k, ent rows i l * ent rows j l) ∧
    (∀ i, ∑ j ∈ range n, ∑ l ∈ range k, ent rows i l * ent rows j l = 0) := by
  have horth := olh_orth h
  have hsum := olh_sum h
  constructor
  · intro i j
    have e1 : ∀ m ∈ range n, (∑ l ∈ range k, ent rows i l * ent rows m l) *
        (∑ l ∈ range k, ent rows m l * ent rows j l)
        = ∑ l ∈ range k, ∑ l' ∈ range k,
            ent rows i l * ent rows j l' * (ent rows m l * ent rows m l') := by
      intro m _
      rw [sum_mul_sum]
      exact sum_congr rfl (fun l _ => sum_congr rfl (fun l' _ => by ring))
    have e2 : ∀ l ∈ range k, ∑ m ∈ range n, ∑ l' ∈ range k,
        ent rows i l * ent rows j l' * (ent rows m l * ent rows m l')
        = colN n * (ent rows i l * ent rows j l) := by
      intro l hl
      have e3 : ∀ l' ∈ range k,
          ∑ m ∈ range n, ent rows i l * ent rows j l' * (ent rows m l * ent rows m l')
          = if l = l' then ent rows i l * ent rows j l' * colN n else 0 := by
        intro l' hl'
        rw [← mul_sum, horth l hl l' hl']
        split_ifs <;> simp
      rw [sum_comm, sum_congr rfl e3, sum_ite_eq, ite_eq_left hl]
      ring
    rw [sum_congr rfl e1, sum_comm, sum_congr rfl e2, mul_sum]
  · intro i
    rw [sum_comm]
    apply sum_eq_zero
    intro l hl
    rw [← mul_sum, hsum l hl, mul_zero]

end OLH
