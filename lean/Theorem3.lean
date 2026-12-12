import Theorem3.PowersOfTwo

/-!
# Theorem 3 (powers of two) and Proposition 2

**Theorem 3.** Let `n = 2^m`.  (a) If `m ≥ 4` is a power of 2, the rule gives an orthogonal Latin
hypercube with `n − 2` columns, so `k*(n) = n − 2`.  (b) For `m ≥ 2`, an orthogonal Latin hypercube
with `n` runs and `n − 2` columns exists if and only if `m` is a power of 2.

(a) is proved as in the paper: the orthogonality of the columns is checked contrast by
contrast (`Theorem3/Rule.lean`), for a primitive element of the field given by Mathlib
(`Theorem3/Field.lean`).  (b) uses Theorem 1 for multiples of 4 and, for 4 runs, the design with 2 columns; that
`3 (4^m − 1)` is not a sum of two squares when `m` is not a power of 2 is proved as in the paper, with
the divisor `2^t − 1` for the odd part `t` of `m` (`Theorem3/PowersOfTwo.lean`).
-/

namespace OLH

/-- **Proposition 2, first statement.**  A run is a list of `m` bits, a contrast is given by a list of
`m` bits, and a column is a list `s` of pairs (weight, contrast).  If the absolute values of the weights
are `1, 2, …, 2^(m−1)` in some order and the contrasts are linearly independent (the map from the runs
to the values of the contrasts is injective), the column is a permutation of the levels. -/
theorem proposition2_levels (m : Nat) (s : List (Int × List Bool)) (hlen : s.length = m)
    (hW : ((s.map Prod.fst).map Int.natAbs).Perm (pows m))
    (hinj : ∀ x ∈ allBits m, ∀ x' ∈ allBits m,
      s.map (fun a => bdot a.2 x) = s.map (fun a => bdot a.2 x') → x = x') :
    ((allBits m).map (colval s)).Perm (levels (2 ^ m)) :=
  latin_core m s hlen hW hinj

/-- **Proposition 2, second statement.**  The inner product of two such columns is `n = 2^m` times the
inner product of their coefficient vectors (`ipG eqB s s'`). -/
theorem proposition2_inner_product (n : Nat) (s s' : List (Int × List Bool))
    (hs : ∀ a ∈ s, a.2.length = n) (hs' : ∀ b ∈ s', b.2.length = n) :
    dot ((allBits n).map (colval s)) ((allBits n).map (colval s')) = (2 : Int) ^ n * ipG eqB s s' :=
  dot_colval n s s' hs hs'

/-- **Theorem 3 (a).**  For `n = 2^m` with `m = 2^j`, `j ≥ 2`: `k*(n) = n − 2`. -/
theorem theorem3_a (j : ℕ) (hj : 2 ≤ j) : KStar (2 ^ 2 ^ j) (2 ^ 2 ^ j - 2) := by
  obtain ⟨h1, h2⟩ := kstar_rule_all j hj
  refine ⟨h1, colsLe_of_not_has ?_⟩
  have hN : 2 ^ 1 ≤ 2 ^ 2 ^ j := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  generalize 2 ^ 2 ^ j = N at *
  have e : N - 2 + 1 = N - 1 := by omega
  rw [e]
  exact h2

/-- **Theorem 3 (b).**  For `m ≥ 2`, an orthogonal Latin hypercube with `2^m` runs and `2^m − 2`
columns exists if and only if `m` is a power of 2. -/
theorem theorem3_b (m : ℕ) (hm : 2 ≤ m) : HasOLH (2 ^ m) (2 ^ m - 2) ↔ ∃ k : ℕ, m = 2 ^ k :=
  olh_pow_two_iff m hm

end OLH
