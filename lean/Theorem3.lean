import Theorem3.Doubling
import Theorem3.PowersOfTwo

/-!
# Theorem 3 (powers of two) and Propositions 3 and 4

**Theorem 3.** Let `n = 2^m`.  (a) If `m ≥ 4` is a power of 2, the rule gives an orthogonal Latin
hypercube with `n − 2` columns, so `k*(n) = n − 2`.  (b) Let `m = 2^k + t` with `k ≥ 2` and `t ≥ 0`.
Then there is an orthogonal Latin hypercube with `n` runs and `n − 2^(t+1)` columns, so
`k*(n) ≥ n − √(2n)` for every `m ≥ 4`.  (c) For `m ≥ 2`, an orthogonal Latin hypercube with `n` runs
and `n − 2` columns exists if and only if `m` is a power of 2.  So `n − 4 ≤ k*(n) ≤ n − 3` when
`m = 2^k + 1` with `k ≥ 2`.

The formal proof of (a) checks the orthogonality of the columns contrast by contrast
(`Theorem3/Rule.lean`), with the finite field from Mathlib (`Theorem3/Field.lean`).  The formal proof of
(b) is the doubling step in the form of contrasts: one step puts one more factor in front of every
contrast (`Theorem3/Plus.lean`).  Proposition 4, the doubling step as a statement about matrices, is
proved separately (`Theorem3/Doubling.lean`).  (c) uses Theorem 1 (a).
-/

namespace OLH

/-- **Proposition 3, first statement.**  A run is a list of `m` bits, a contrast is given by a list of
`m` bits, and a column is a list `s` of pairs (weight, contrast).  If the absolute values of the weights
are `1, 2, …, 2^(m−1)` in some order and the contrasts are linearly independent (the map from the runs
to the values of the contrasts is injective), the column is a permutation of the levels. -/
theorem proposition3_levels (m : Nat) (s : List (Int × List Bool)) (hlen : s.length = m)
    (hW : ((s.map Prod.fst).map Int.natAbs).Perm (pows m))
    (hinj : ∀ x ∈ allBits m, ∀ x' ∈ allBits m,
      s.map (fun a => bdot a.2 x) = s.map (fun a => bdot a.2 x') → x = x') :
    ((allBits m).map (colval s)).Perm (levels (2 ^ m)) :=
  latin_core m s hlen hW hinj

/-- **Proposition 3, second statement.**  The inner product of two such columns is `n = 2^m` times the
inner product of their coefficient vectors (`ipG eqB s s'`). -/
theorem proposition3_inner_product (n : Nat) (s s' : List (Int × List Bool))
    (hs : ∀ a ∈ s, a.2.length = n) (hs' : ∀ b ∈ s', b.2.length = n) :
    dot ((allBits n).map (colval s)) ((allBits n).map (colval s')) = (2 : Int) ^ n * ipG eqB s s' :=
  dot_colval n s s' hs hs'

/-- **Proposition 4 (doubling), one step.**  `AdjF n P D` says that `P` and `D` are lists of columns
`(x, s)` with `n` runs: the columns `x` form two orthogonal Latin hypercubes `X` and `Y`, the sign
columns `s` of each list are mutually orthogonal and split their columns, and `XᵀT = SᵀY`.  The step
gives the same for `2n` runs, with the columns `(X + nS, Y − nT; X − nS, −Y − nT)` and
`(Y − nT, X + nS; Y + nT, −X + nS)`. -/
theorem proposition4_step (n : Nat) (P D : List SCol) (h : AdjF n P D) :
    AdjF (n + n) (dstep n n P D) (dstep (-(n : Int)) n D P) :=
  adjF_step n P D h

/-- **Proposition 4 (doubling).**  After `t` steps: an orthogonal Latin hypercube with `2^t n` runs and
`2^t K` columns. -/
theorem proposition4 (n K t : Nat) (P D : List SCol) (h : AdjF n P D) (hP : P.length = K)
    (hD : D.length = K) : HasOLH (2 ^ t * n) (2 ^ t * K) :=
  doubling n K t P D h hP hD

/-- **Theorem 3 (a).**  For `n = 2^m` with `m = 2^j`, `j ≥ 2`: `k*(n) = n − 2`. -/
theorem theorem3_a (j : ℕ) (hj : 2 ≤ j) : KStar (2 ^ 2 ^ j) (2 ^ 2 ^ j - 2) := by
  obtain ⟨h1, h2⟩ := kstar_rule_all j hj
  refine ⟨h1, colsLe_of_not_has ?_⟩
  have hN : 2 ^ 1 ≤ 2 ^ 2 ^ j := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  generalize 2 ^ 2 ^ j = N at *
  have e : N - 2 + 1 = N - 1 := by omega
  rw [e]
  exact h2

/-- **Theorem 3 (b).**  For `k ≥ 2` and `t ≥ 0`, an orthogonal Latin hypercube with `n = 2^(2^k + t)`
runs and `n − 2^(t+1)` columns exists. -/
theorem theorem3_b (k t : ℕ) (hk : 2 ≤ k) :
    HasOLH (2 ^ (2 ^ k + t)) (2 ^ (2 ^ k + t) - 2 ^ (t + 1)) :=
  rule_plus_all k t hk

/-- **Theorem 3 (b), second statement.**  For every `m ≥ 4` there is an orthogonal Latin hypercube
with `n = 2^m` runs and `n − c` columns with `c² ≤ 2n`, that is, `k*(n) ≥ n − √(2n)`. -/
theorem theorem3_b_sqrt (m : ℕ) (hm : 4 ≤ m) :
    ∃ c : ℕ, c * c ≤ 2 * 2 ^ m ∧ HasOLH (2 ^ m) (2 ^ m - c) :=
  pow_two_all m hm

/-- **Theorem 3 (c).**  For `m ≥ 2`, an orthogonal Latin hypercube with `2^m` runs and `2^m − 2`
columns exists if and only if `m` is a power of 2. -/
theorem theorem3_c (m : ℕ) (hm : 2 ≤ m) : HasOLH (2 ^ m) (2 ^ m - 2) ↔ ∃ k : ℕ, m = 2 ^ k :=
  olh_pow_two_iff m hm

/-- **Theorem 3 (c), second statement.**  For `n = 2^(2^k + 1)` with `k ≥ 2` (32, 512, 131072, … runs):
`n − 4 ≤ k*(n) ≤ n − 3`. -/
theorem theorem3_c_plus_one (k : ℕ) (hk : 2 ≤ k) :
    HasOLH (2 ^ (2 ^ k + 1)) (2 ^ (2 ^ k + 1) - 4) ∧ ColsLe (2 ^ (2 ^ k + 1)) (2 ^ (2 ^ k + 1) - 3) := by
  obtain ⟨h1, h2⟩ := pow_two_plus_one k hk
  refine ⟨h1, colsLe_of_not_has ?_⟩
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hN : 2 ^ 2 ≤ 2 ^ (2 ^ k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (2 ^ k + 1) = N at *
  have e : N - 3 + 1 = N - 2 := by omega
  rw [e]
  exact h2

end OLH
