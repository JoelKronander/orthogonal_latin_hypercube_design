import Theorem1.Criterion
import Theorem1.Reduction
import Theorem1.Rational
import Theorem1.ThreeSquares
import Theorem1.FiveModEight
import Theorem1.ClassesMod24
import Theorem1.Table
import Theorem1.NineteenMod24
import Theorem1.PrimeDividesN
import Theorem1.SaturatedOdd

/-!
# Theorem 1 (upper bounds) and the reduction lemma

**Theorem 1** of the paper is a table: for `n ≡ 0, 1, 3 (mod 4)` it gives a condition that is necessary
for a design with at least `n − 1`, `n − 2` or `n − 3` columns.  `theorem1` at the end of this file states
it.  The statements `theorem1_a`, `theorem1_a_sum_of_two_squares`, `theorem1_a_equivalent`,
`theorem1_a_mod_twelve` and `theorem1_b` are the form with residue classes, which the paper gives as
consequences of the table (Section 3).  The comments of the Lean files call them Theorem 1 (a) and
Theorem 1 (b), as earlier versions of the paper did:

(a) Let `n` be divisible by 4.  Then `k*(n) ≤ n − 2`.  If an orthogonal Latin hypercube
with `n` runs and `n − 2` columns exists, then `3(n² − 1)` is a sum of two squares.  Equivalent
conditions are that every prime `p ≡ 3 (mod 4)` divides `3(n² − 1)` to an even power, and that the
equation `x² + y² = 3(n² − 1)z²` has an integer solution with `z ≠ 0`.  In particular `k*(n) ≤ n − 3`
for every `n ≡ 0` or `8 (mod 12)`.

(b) Let `n ≥ 3` be odd.  Then `k*(n) ≤ n − 2` unless `n` is a perfect square that is not divisible by
3.  Moreover `k*(n) ≤ n − 3` if `n ≡ 5 (mod 8)`, if `n ≡ 19 (mod 24)`, or if a prime `p` divides `n` to an
odd power, where `p ≡ 2 (mod 3)` when `n ≡ 1 (mod 4)` and `p ≡ 5` or `7 (mod 12)` when `n ≡ 3 (mod 4)`; and
`k*(n) ≤ n − 4` if `n ≡ 7 (mod 8)` or `n ≡ 13, 17` or `21 (mod 24)`.

The statements are those of the paper.  The proof is not the printed one: the paper proves Theorem 1
from a completion lemma (Section 3), and the proof here is an earlier and longer one,
which Appendix B of the paper describes.  Apart from the statements on `n − 1` columns, every part starts
from a reduction lemma (`reduction` in `Theorem1/Reduction.lean`, proved with Lagrange's
theorem on sums of four squares and reflections): if 4 divides `n + r`, a design with `k` columns gives
`r + 1` mutually orthogonal vectors with `n + r − k` rational coordinates and squared lengths
`S n, S, …, S`.  Then: (a) `r = 0`, a vector of `ℚ²`, and the theorem on sums of two squares from
Mathlib (`Theorem1/SumOfTwoSquares.lean`); `n ≡ 7 (mod 8)`: `r = 1`, two vectors of `ℚ⁴`
(`Theorem1/ThreeSquares.lean`); `n ≡ 19 (mod 24)`: `r = 1`, two vectors of `ℚ³`
(`Theorem1/NineteenMod24.lean`); `n ≡ 5 (mod 8)`: `r = 3`, four vectors of `ℚ⁵`
(`Theorem1/FiveModEight.lean`); `n ≡ 13, 17, 21 (mod 24)`: `r = 3`, four vectors of `ℚ⁶`
(`Theorem1/ClassesMod24.lean`); a prime that divides `n` to an odd power: the equations of the classes
`5 (mod 8)` and `19 (mod 24)`, which hold for every `n ≡ 1` and every `n ≡ 3 (mod 4)`, read modulo that
prime (`Theorem1/PrimeDividesN.lean`).  The statements on `n − 1` columns are proved with determinants and
congruences (`Theorem1/Saturated.lean`, `Theorem1/SaturatedOdd.lean`).  The files are in `Theorem1/`.

The reduction lemma is proved for rational vectors that are mutually orthogonal, have squared length `S`
and sum to zero (`reduction_rat`), and for such vectors the condition of (a) is also sufficient
(`Theorem1/Rational.lean`); `Remarks.lean` states both.
-/

namespace OLH

open OLHForms

/-- The bound of Section 3 that needs no theorem: a design with `n ≥ 2` runs has at most `n − 1`
columns. -/
theorem cols_le_pred {n : ℕ} (hn : 2 ≤ n) : ColsLe n (n - 1) := by
  intro j D hD
  have := cols_lt_runs hD hn
  omega

/-- **Reduction lemma** (Appendix B of the paper).  `colN n` is the squared length `S = n(n² − 1)/3` of a column, and
`OLHCancel.dot m x y` is the inner product of the first `m` coordinates.  If an OLH(n, k) exists and 4
divides `n + r`, then there are vectors `a 0, …, a r` with `n + r − k` rational coordinates that are
mutually orthogonal, with `a 0 · a 0 = S n` and `a j · a j = S` for `1 ≤ j ≤ r`.  (The proofs use
`r = 0, 1, 3`.  For `r = 0` this is the last statement of the completion lemma of Section 3.) -/
theorem reduction_lemma {n k r M : ℕ} (hn : 2 ≤ n) (hM : n + r = 4 * M) (hk : k ≤ n)
    {rows : List (List Int)} (h : IsOLH n k rows) :
    ∃ a : ℕ → ℕ → ℚ, ∀ j, j < r + 1 → ∀ j', j' < r + 1 →
      OLHCancel.dot (n + r - k) (a j) (a j')
        = if j = j' then (if j = 0 then ((OLHDist.colN n : ℤ) : ℚ) * n else ((OLHDist.colN n : ℤ) : ℚ))
          else 0 :=
  OLHCancel.reduction hn hM hk h

/-- **Theorem 1 (a), the bound.**  If 4 divides `n`, then `k*(n) ≤ n − 2`. -/
theorem theorem1_a {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) : ColsLe n (n - 2) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e : n - 2 + 1 = n - 1 := by omega
  rw [e] at hD
  exact OLHCancel.no_saturated_of_four_dvd hn h4 hD

/-- **Theorem 1 (a), the condition.**  If 4 divides `n` and an orthogonal Latin hypercube with `n` runs
and `n − 2` columns exists, then `3(n² − 1)` is a sum of two squares. -/
theorem theorem1_a_sum_of_two_squares {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) (h : HasOLH n (n - 2)) :
    ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2 := by
  obtain ⟨D, hD⟩ := h
  exact sq_add_sq_of_four_dvd n (by omega) h4 D hD

/-- **Theorem 1 (a), the equivalent conditions.**  A positive integer `N` is a sum of two squares
exactly when every prime `q ≡ 3 (mod 4)` divides it to an even power, and exactly when
`x² + y² = N z²` has an integer solution with `z ≠ 0`. -/
theorem theorem1_a_equivalent (N : ℕ) (hN : 0 < N) :
    ((∃ a b : ℕ, N = a ^ 2 + b ^ 2) ↔ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (multiplicity q N)) ∧
    ((∃ a b : ℕ, N = a ^ 2 + b ^ 2) ↔ ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = (N : ℤ) * (z * z)) :=
  ⟨sq_add_sq_iff_even N, (law_iff_sq_add_sq N hN).symm⟩

/-- **Theorem 1 (a), last statement.**  `k*(n) ≤ n − 3` for every `n ≡ 0` or `8 (mod 12)`. -/
theorem theorem1_a_mod_twelve {n : ℕ} (hn : 4 ≤ n) (h : n % 12 = 0 ∨ n % 12 = 8) :
    ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e : n - 3 + 1 = n - 2 := by omega
  rw [e] at hD
  exact no_olh_zero_or_eight_mod_twelve hn h D hD

/-- **Theorem 1 (b).**  Let `n ≥ 3`.  Then `k*(n) ≤ n − 2` unless `n` is a perfect square that is not
divisible by 3; `k*(n) ≤ n − 3` if `n ≡ 5 (mod 8)`, if `n ≡ 19 (mod 24)`, or if a prime `p` divides `n`
to an odd power, where `p ≡ 2 (mod 3)` when `n ≡ 1 (mod 4)` and `p ≡ 5` or `7 (mod 12)` when
`n ≡ 3 (mod 4)`; and `k*(n) ≤ n − 4` if `n ≡ 7 (mod 8)` or `n ≡ 13, 17` or `21 (mod 24)`.  (The paper
states it for odd `n`; the first statement also holds for even `n`, and the cases of the other two
contain odd numbers only.) -/
theorem theorem1_b {n : ℕ} (hn : 3 ≤ n) :
    (¬ (n % 3 ≠ 0 ∧ ∃ m, n = m * m) → ColsLe n (n - 2)) ∧
    ((n % 8 = 5 ∨ n % 24 = 19 ∨
        ∃ p t n₀ : ℕ, p.Prime ∧ n = p ^ (2 * t + 1) * n₀ ∧ ¬ p ∣ n₀ ∧
          ((n % 4 = 1 ∧ p % 3 = 2) ∨ (n % 4 = 3 ∧ (p % 12 = 5 ∨ p % 12 = 7)))) →
      ColsLe n (n - 3)) ∧
    ((n % 8 = 7 ∨ n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 21) → ColsLe n (n - 4)) := by
  refine ⟨fun hsq => ?_, fun h => ?_, fun h => ?_⟩
  · apply colsLe_of_not_has
    rintro ⟨D, hD⟩
    have e : n - 2 + 1 = n - 1 := by omega
    rw [e] at hD
    obtain ⟨_, h3, m, hm⟩ := saturated_only_odd_square hn D hD
    exact hsq ⟨h3, m, hm⟩
  · have e : n - 3 + 1 = n - 2 := by omega
    rcases h with h | h | ⟨p, t, n₀, hp, hpn, hn0, hc⟩
    · apply colsLe_of_not_has
      rintro ⟨D, hD⟩
      rw [e] at hD
      exact OLHCancel.no_olh_five_mod_eight_two h D hD
    · apply colsLe_of_not_has
      rintro ⟨D, hD⟩
      rw [e] at hD
      exact OLHCancel.no_olh_nineteen_two h D hD
    · exact colsLe_prime_divides hp hpn hn0 hc
  · have hn4 : 4 ≤ n := by rcases h with h | h | h | h <;> omega
    apply colsLe_of_not_has
    rintro ⟨D, hD⟩
    have e : n - 4 + 1 = n - 3 := by omega
    rw [e] at hD
    rcases h with h | h | h | h
    · exact OLHCancel.no_olh_seven_mod_eight_three h D hD
    · exact OLHCancel.no_olh_plus_three (Or.inl h) D hD
    · exact OLHCancel.no_olh_plus_three (Or.inr (Or.inl h)) D hD
    · exact OLHCancel.no_olh_plus_three (Or.inr (Or.inr h)) D hD

/-- **Theorem 1, as the table of Section 3.**  Let `n ≥ 3`.  A design with at least `n − j` columns
gives one with exactly `n − j` columns (`exists_fewer`), so the row `k ≥ n − j` of the table is stated
for `HasOLH n (n − j)`.

* `n ≡ 0 (mod 4)`: `n − 1` columns are impossible; `n − 2` columns only if `3(n² − 1)` is a sum of two
  squares.
* `n ≡ 1 (mod 4)`: `n − 1` columns only if `n` is a square and 3 does not divide `n`; `n − 2` columns
  only if no prime `p ≡ 2 (mod 3)` divides `n` to an odd power; `n − 3` columns only if
  `M = (n + 1) / gcd(n + 1, 3)` is a sum of two squares.
* `n ≡ 3 (mod 4)`: `n − 1` columns are impossible; `n − 2` columns only if no prime `p ≡ 5` or
  `7 (mod 12)` divides `n` to an odd power; `n − 3` columns only if `n ≡ 3 (mod 8)`.

The cell `M` is `OLHCancel.no_olh_three_of_not_sq_add_sq` (`Theorem1/Table.lean`); the other cells
are `theorem1_a`, `theorem1_a_sum_of_two_squares` and `theorem1_b`. -/
theorem theorem1 {n : ℕ} (hn : 3 ≤ n) :
    (n % 4 = 0 →
      ¬ HasOLH n (n - 1) ∧
      (HasOLH n (n - 2) → ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2)) ∧
    (n % 4 = 1 →
      (HasOLH n (n - 1) → (∃ m, n = m * m) ∧ n % 3 ≠ 0) ∧
      (HasOLH n (n - 2) →
        ∀ p t n₀ : ℕ, p.Prime → n = p ^ (2 * t + 1) * n₀ → ¬ p ∣ n₀ → p % 3 ≠ 2) ∧
      (HasOLH n (n - 3) → ∃ a b : ℕ, (n + 1) / Nat.gcd (n + 1) 3 = a ^ 2 + b ^ 2)) ∧
    (n % 4 = 3 →
      ¬ HasOLH n (n - 1) ∧
      (HasOLH n (n - 2) →
        ∀ p t n₀ : ℕ, p.Prime → n = p ^ (2 * t + 1) * n₀ → ¬ p ∣ n₀ → p % 12 ≠ 5 ∧ p % 12 ≠ 7) ∧
      (HasOLH n (n - 3) → n % 8 = 3)) := by
  refine ⟨fun h4 => ⟨?_, fun h => ?_⟩, fun h4 => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun h4 => ⟨?_, fun h => ?_, fun h => ?_⟩⟩
  · rintro ⟨D, hD⟩
    have := theorem1_a (by omega) h4 (n - 1) D hD
    omega
  · exact theorem1_a_sum_of_two_squares (by omega) h4 h
  · obtain ⟨D, hD⟩ := h
    by_contra hcon
    have := (theorem1_b hn).1 (fun hh => hcon ⟨hh.2, hh.1⟩) (n - 1) D hD
    omega
  · intro p t n₀ hp hpn hn0 h2
    obtain ⟨D, hD⟩ := h
    have := (theorem1_b hn).2.1
      (Or.inr (Or.inr ⟨p, t, n₀, hp, hpn, hn0, Or.inl ⟨h4, h2⟩⟩)) (n - 2) D hD
    omega
  · by_contra hM
    obtain ⟨D, hD⟩ := h
    exact OLHCancel.no_olh_three_of_not_sq_add_sq h4 (by omega) hM D hD
  · rintro ⟨D, hD⟩
    have hsq : ¬ (n % 3 ≠ 0 ∧ ∃ m, n = m * m) := by
      rintro ⟨_, m, hm⟩
      have h := Nat.mul_mod m m 4
      have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
      rw [← hm] at h
      generalize m % 4 = r at h hlt
      interval_cases r <;> omega
    have := (theorem1_b hn).1 hsq (n - 1) D hD
    omega
  · intro p t n₀ hp hpn hn0
    obtain ⟨D, hD⟩ := h
    constructor
    · intro h5
      have := (theorem1_b hn).2.1
        (Or.inr (Or.inr ⟨p, t, n₀, hp, hpn, hn0, Or.inr ⟨h4, Or.inl h5⟩⟩)) (n - 2) D hD
      omega
    · intro h7
      have := (theorem1_b hn).2.1
        (Or.inr (Or.inr ⟨p, t, n₀, hp, hpn, hn0, Or.inr ⟨h4, Or.inr h7⟩⟩)) (n - 2) D hD
      omega
  · by_contra h8
    obtain ⟨D, hD⟩ := h
    have h7 : n % 8 = 7 := by omega
    have := (theorem1_b hn).2.2 (Or.inl h7) (n - 3) D hD
    omega

end OLH
