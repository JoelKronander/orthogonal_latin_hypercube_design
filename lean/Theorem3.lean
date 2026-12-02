import Theorem3.Doubling
import Theorem3.PowersOfTwo
import Theorem3.ArrayExamples

/-!
# Theorem 3 (powers of two) and Propositions 3, 4 and 5

**Theorem 3.** Let `n = 2^m`.  (a) If `m ≥ 4` is a power of 2, the rule gives an orthogonal Latin
hypercube with `n − 2` columns, so `k*(n) = n − 2`.  (b) Let `m = 2^k + t` with `k ≥ 2` and `t ≥ 0`.
Then there is an orthogonal Latin hypercube with `n` runs and `n − 2^(t+1)` columns, so
`k*(n) ≥ n − √(2n)` for every `m ≥ 4`.  (c) For `m ≥ 2`, an orthogonal Latin hypercube with `n` runs
and `n − 2` columns exists if and only if `m` is a power of 2.  So `n − 4 ≤ k*(n) ≤ n − 3` when
`m = 2^k + 1` with `k ≥ 2`.  (d) For `m = 6, 7, 10, 11, 12` there is an orthogonal Latin hypercube with
`n` runs and `n − 4` columns, a design of Proposition 5.  So `n − 4 ≤ k*(n) ≤ n − 3` for every `m`
from 5 to 12 other than 8.

The proofs are those of the paper.  (a): the orthogonality of the columns is checked contrast by
contrast (`Theorem3/Rule.lean`), for a primitive element of the field given by Mathlib
(`Theorem3/Field.lean`).  (b): Proposition 4, the doubling step for marked columns, applied `t` times to
the rule and the rule with the second weight sequence reversed (`Theorem3/Plus.lean`).  (c) uses
Theorem 1 (a).  (d): Proposition 5 (`Theorem3/Array.lean`) with the sequences of
`Theorem3/ArrayExamples.lean`; the kernel evaluates its conditions.  The doubling step for arbitrary
designs, as a statement about matrices, is in `Further.lean` (`doubling_matrix`, proved in
`Theorem3/Doubling.lean`).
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

/-- **Proposition 4 (doubling), one step.**  A marked column is a column of the kind of Proposition 3,
a list of pairs (weight, contrast), together with one of its contrasts, the mark.  `Adj m P D` says that
`P` and `D` are lists of marked columns for `m` factors that are adjoint: in each list the columns are
of the kind of Proposition 3 and contain their marks, different columns are orthogonal and have
different marks, and the mark of a column `c'` of `D` has the same coefficient in a column `c` of `P`
as the mark of `c` has in `c'`.  The step adds one factor, written first.  A column `c` of `P` with the
mark `r` becomes `c(0, ·) + 2^m χ(1, r)` with the mark `(0, r)`, and a column `c'` of `D` with the mark
`s` becomes `−2^m χ(0, s) + c'(1, ·)` with the mark `(1, s)` (`stepG (2^m) P D`).  The same with `P` and
`D` exchanged and `−2^m` in place of `2^m` gives the second list, and the two lists are adjoint. -/
theorem proposition4_step (m : Nat) (P D : List MCol) (h : Adj m P D) :
    Adj (m + 1) (stepG (2 ^ m) P D) (stepG (-(2 ^ m)) D P) :=
  adj_step m P D h

/-- **Proposition 4 (doubling).**  After `t` steps, adjoint lists of `K` marked columns for `m` factors
give an orthogonal Latin hypercube with `2^(m+t)` runs and `2^t K` columns. -/
theorem proposition4 (m K t : Nat) (P D : List MCol) (h : Adj m P D) (hP : P.length = K)
    (hD : D.length = K) : HasOLH (2 ^ (m + t)) (2 ^ t * K) :=
  adj_plus m K t P D h hP hD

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

/-- A number below `2^b` that is none of `2^0, …, 2^(b−1)` is not a power of 2. -/
theorem not_pow_two (m b : ℕ) (hb : m < 2 ^ b) (h : ∀ k < b, m ≠ 2 ^ k) : ¬ ∃ k : ℕ, m = 2 ^ k := by
  rintro ⟨k, rfl⟩
  by_cases hk : k < b
  · exact h k hk rfl
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_lt hk)
    omega

/-- **Proposition 5 (four blocks).**  The runs are the bit vectors of length `r + 2`.  `c` holds the
coefficients of `τ^r = Σ c_i τ^i`, so that `sv c e` is the vector of `τ^e`, and `Q = 2^r − 1` is the
order of `τ` (`hper`, `hnr`).  A row of the array is given by the terms (weight, exponent) of its four
blocks, with the shift of the block added to the exponents.  If in every row the weights are
`±1, ±2, …, ±2^(r+1)`, each once, and the contrasts of its column are linearly independent (`hrows`),
and if the product of the array with its transpose is diagonal (`hcorr`), then the columns, one for
every row and every `j < Q`, form an orthogonal Latin hypercube with `2^(r+2)` runs and
`rows.length · Q` columns.  The four conditions are finite computations (`Theorem3/Array.lean`). -/
theorem proposition5 (r Q : ℕ) (c : List Bool) (rows : List OLHArr.Row)
    (hc : c.length = r) (hr : 0 < r) (hc0 : c.headD false = true) (hQ : 0 < Q)
    (hper : OLHArr.sv c Q = OLHArr.sv c 0)
    (hnr : OLHArr.noRet c (OLHArr.sv c 0) (Q - 1) (OLHArr.sv c 1) = true)
    (hrows : rows.all (fun R => OLHArr.rowOK (r + 2) (OLHArr.sv c) R) = true)
    (hcorr : OLHArr.rowsOK Q rows = true) :
    IsOLH (2 ^ (r + 2)) (rows.length * Q)
      (design (r + 2) (OLHArr.arraySpecs (OLHArr.sv c) Q rows)) :=
  OLHArr.array_isOLH r Q c rows hc hr hc0 hQ hper hnr hrows hcorr

/-- **Theorem 3 (d).**  Orthogonal Latin hypercubes with `n − 4` columns for 64, 128, 1024, 2048 and
4096 runs.  Each is a design of Proposition 5. -/
theorem theorem3_d :
    HasOLH 64 60 ∧ HasOLH 128 124 ∧ HasOLH 1024 1020 ∧ HasOLH 2048 2044 ∧ HasOLH 4096 4092 :=
  ⟨⟨_, OLHArr.olh_64_60⟩, ⟨_, OLHArr.olh_128_124⟩, ⟨_, OLHArr.olh_1024_1020⟩,
   ⟨_, OLHArr.olh_2048_2044⟩, ⟨_, OLHArr.olh_4096_4092⟩⟩

/-- **Theorem 3 (d), second statement.**  For `n = 2^m` with `m` from 5 to 12 other than 8:
`n − 4 ≤ k*(n) ≤ n − 3`. -/
theorem theorem3_d_range (m : ℕ) (h5 : 5 ≤ m) (h12 : m ≤ 12) (h8 : m ≠ 8) :
    HasOLH (2 ^ m) (2 ^ m - 4) ∧ ColsLe (2 ^ m) (2 ^ m - 3) := by
  have hno : ∀ m : ℕ, 2 ≤ m → (¬ ∃ k : ℕ, m = 2 ^ k) → ColsLe (2 ^ m) (2 ^ m - 3) := by
    intro m hm hnp
    apply colsLe_of_not_has
    have hN : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have e : 2 ^ m - 3 + 1 = 2 ^ m - 2 := by omega
    rw [e]
    exact no_olh_pow_two m hm hnp
  have hm : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact theorem3_c_plus_one 2 (by norm_num)
  · exact ⟨theorem3_d.1, hno 6 (by norm_num) (not_pow_two 6 3 (by norm_num) (by decide))⟩
  · exact ⟨theorem3_d.2.1, hno 7 (by norm_num) (not_pow_two 7 3 (by norm_num) (by decide))⟩
  · exact theorem3_c_plus_one 3 (by norm_num)
  · exact ⟨theorem3_d.2.2.1, hno 10 (by norm_num) (not_pow_two 10 4 (by norm_num) (by decide))⟩
  · exact ⟨theorem3_d.2.2.2.1, hno 11 (by norm_num) (not_pow_two 11 4 (by norm_num) (by decide))⟩
  · exact ⟨theorem3_d.2.2.2.2, hno 12 (by norm_num) (not_pow_two 12 4 (by norm_num) (by decide))⟩

end OLH
