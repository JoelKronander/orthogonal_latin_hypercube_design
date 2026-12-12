import Theorem1.Criterion
import Theorem1.FourDividesN
import Theorem1.Rational
import Theorem1.ThreeSquares
import Theorem1.PrimeDividesNPlusOne
import Theorem1.PrimeDividesN
import Theorem1.Classes
import Theorem1.SaturatedOdd

/-!
# Theorem 1 (upper bounds) and the completion lemma

**Theorem 1** of the paper is a table: for `n ≡ 0, 1, 3 (mod 4)` it gives a condition that is necessary
for a design with at least `n − 1`, `n − 2` or `n − 3` columns.  `theorem1` states it.

The proof is that of Section 3 of the paper.

* The completion lemma (`completion_lemma`, `completion_lemma_pair`; `Theorem1/Completion.lean`):
  Lagrange's theorem on sums of four squares, the quaternion vectors on blocks of four coordinates,
  and reflections that turn them onto the columns one at a time.  For `n = 4M + r` it gives the
  equations of the proof (`Theorem1/FourDividesN.lean` for `r = 0`, `Theorem1/Equations.lean` for odd `n`).
* `n ≡ 0 (mod 4)`: `Theorem1/FourDividesN.lean` and `Theorem1/SumOfTwoSquares.lean`.
* Odd `n` and `n − 1` columns: a determinant, and the inner products of two runs
  (`Theorem1/SaturatedOdd.lean`, `Theorem1/Saturated.lean`).
* The parity test (`parity_test` in `Theorem1/Parity.lean`).
* `n ≡ 1 (mod 4)`: the cell `M ∈ Σ₂` (`Theorem1/PrimeDividesNPlusOne.lean`) and the primes
  `p ≡ 2 (mod 3)` (`Theorem1/PrimeDividesN.lean`).
* `n ≡ 3 (mod 4)`: three squares (`Theorem1/ThreeSquares.lean`), and the primes `p ≡ 5, 7 (mod 12)` by
  the argument with three vectors of a plane (`Theorem1/Parity.lean`, `Theorem1/PrimeDividesN.lean`).

The statements `theorem1_four_dvd`, `theorem1_mod_twelve` and `theorem1_odd` are the consequences of
the table that the paper gives after it: the bounds in residue classes (`Theorem1/Classes.lean` for the
classes 5 modulo 8 and 19 modulo 24).  `sum_of_two_squares_equivalent` has the equivalent forms of the
condition that a number is a sum of two squares.

The completion lemma uses of a design only that its columns are mutually orthogonal, have squared
length `S` and sum to zero, and for such vectors the condition for `n − 2` columns is also sufficient
when 4 divides `n` (`Theorem1/Rational.lean`); `Remarks.lean` states both.
-/

namespace OLH

open OLHForms

/-- The bound of Section 3 that needs no theorem: a design with `n ≥ 2` runs has at most `n − 1`
columns. -/
theorem cols_le_pred {n : ℕ} (hn : 2 ≤ n) : ColsLe n (n - 1) := by
  intro j D hD
  have := cols_lt_runs hD hn
  omega

/-- **Completion lemma** (Section 3), as an equation.  `colN n` is the squared length
`S = n(n² − 1)/3` of a column, and `OLHCancel.wdot S r m x y` is the inner product of the first `m`
coordinates with weight `S` on the first `r` of them.  Let `n = 4M + r`.  If an OLH(n, k) with `k ≤ 4M`
exists, there are `r + 4M − k` rational numbers `c_i` with
`S n = S (c₀² + … + c_(r−1)²) + (c_r² + … )`.  Dividing the last `4M − k` of them by `S` gives the
equation of the paper: `n` is a sum of `r` squares plus `S` times a sum of `4M − k` squares, the squares
of the coefficients of the all-ones vector in the basis vectors that are not columns. -/
theorem completion_lemma {n k r M : ℕ} (hn : 2 ≤ n) (hM : n = 4 * M + r) (hk : k ≤ 4 * M)
    {rows : List (List Int)} (h : IsOLH n k rows) :
    ∃ c : ℕ → ℚ, OLHCancel.wdot ((OLHDist.colN n : ℤ) : ℚ) r (r + 4 * M - k) c c
      = ((OLHDist.colN n : ℤ) : ℚ) * n :=
  OLHCancel.completion hn hM hk h

/-- **Completion lemma**, for `n = 4M + 3` and `n − 2` columns: the all-ones vector and the column that
is left are combinations of the three basis vectors of squared length 1, and their coefficients are
two orthogonal vectors `g` and `g'` of `ℚ³` with `g · g = n` and `g' · g' = S`. -/
theorem completion_lemma_pair {n M : ℕ} (hn : 2 ≤ n) (hM : n = 4 * M + 3)
    {rows : List (List Int)} (h : IsOLH n (4 * M + 1) rows) :
    ∃ g g' : ℕ → ℚ, OLHCancel.dot 3 g g = (n : ℚ) ∧
      OLHCancel.dot 3 g' g' = ((OLHDist.colN n : ℤ) : ℚ) ∧ OLHCancel.dot 3 g g' = 0 :=
  OLHCancel.completion_pair hn hM h

/-- **Theorem 1**, the table of Section 3.  Let `n ≥ 3`.  A design with at least `n − j` columns
gives one with exactly `n − j` columns (`exists_fewer`), so the row `k ≥ n − j` of the table is stated
for `HasOLH n (n − j)`.

* `n ≡ 0 (mod 4)`: `n − 1` columns are impossible; `n − 2` columns only if `3(n² − 1)` is a sum of two
  squares.
* `n ≡ 1 (mod 4)`: `n − 1` columns only if `n` is a square and 3 does not divide `n`; `n − 2` columns
  only if no prime `p ≡ 2 (mod 3)` divides `n` to an odd power; `n − 3` columns only if
  `M = (n + 1) / gcd(n + 1, 3)` is a sum of two squares.
* `n ≡ 3 (mod 4)`: `n − 1` columns are impossible; `n − 2` columns only if no prime `p ≡ 5` or
  `7 (mod 12)` divides `n` to an odd power; `n − 3` columns only if `n ≡ 3 (mod 8)`. -/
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
    exact OLHCancel.no_saturated_of_four_dvd (by omega) h4 hD
  · obtain ⟨D, hD⟩ := h
    exact sq_add_sq_of_four_dvd n (by omega) h4 D hD
  · obtain ⟨D, hD⟩ := h
    obtain ⟨_, h3, m, hm⟩ := saturated_only_odd_square hn D hD
    exact ⟨⟨m, hm⟩, h3⟩
  · intro p t n₀ hp hpn hn0 h2
    obtain ⟨D, hD⟩ := h
    have := colsLe_prime_divides hp hpn hn0 (Or.inl ⟨h4, h2⟩) (n - 2) D hD
    omega
  · by_contra hM
    obtain ⟨D, hD⟩ := h
    exact OLHCancel.no_olh_three_of_not_sq_add_sq h4 (by omega) hM D hD
  · rintro ⟨D, hD⟩
    obtain ⟨_, _, m, hm⟩ := saturated_only_odd_square hn D hD
    have h := Nat.mul_mod m m 4
    have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [← hm] at h
    generalize m % 4 = r at h hlt
    interval_cases r <;> omega
  · intro p t n₀ hp hpn hn0
    obtain ⟨D, hD⟩ := h
    constructor
    · intro h5
      have := colsLe_prime_divides hp hpn hn0 (Or.inr ⟨h4, Or.inl h5⟩) (n - 2) D hD
      omega
    · intro h7
      have := colsLe_prime_divides hp hpn hn0 (Or.inr ⟨h4, Or.inr h7⟩) (n - 2) D hD
      omega
  · by_contra h8
    obtain ⟨D, hD⟩ := h
    exact OLHCancel.no_olh_seven_mod_eight_three (by omega) D hD

/-! ## Consequences of the table: the bounds in residue classes -/

/-- **Multiples of 4.**  If 4 divides `n`, then `k*(n) ≤ n − 2`. -/
theorem theorem1_four_dvd {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) : ColsLe n (n - 2) := by
  apply colsLe_of_not_has
  have e : n - 2 + 1 = n - 1 := by omega
  rw [e]
  exact ((theorem1 (by omega)).1 h4).1

/-- **Sums of two squares, the equivalent conditions.**  A positive integer `N` is a sum of two squares
exactly when every prime `q ≡ 3 (mod 4)` divides it to an even power, and exactly when
`x² + y² = N z²` has an integer solution with `z ≠ 0`. -/
theorem sum_of_two_squares_equivalent (N : ℕ) (hN : 0 < N) :
    ((∃ a b : ℕ, N = a ^ 2 + b ^ 2) ↔ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (multiplicity q N)) ∧
    ((∃ a b : ℕ, N = a ^ 2 + b ^ 2) ↔ ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = (N : ℤ) * (z * z)) :=
  ⟨sq_add_sq_iff_even N, (law_iff_sq_add_sq N hN).symm⟩

/-- **Multiples of 4, the classes modulo 12.**  `k*(n) ≤ n − 3` for every `n ≡ 0` or `8 (mod 12)`. -/
theorem theorem1_mod_twelve {n : ℕ} (hn : 4 ≤ n) (h : n % 12 = 0 ∨ n % 12 = 8) :
    ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e : n - 3 + 1 = n - 2 := by omega
  rw [e] at hD
  exact no_olh_zero_or_eight_mod_twelve hn h D hD

/-- **Odd `n`, the bounds in residue classes.**  Let `n ≥ 3`.  Then `k*(n) ≤ n − 2` unless `n` is a perfect square that is not
divisible by 3; `k*(n) ≤ n − 3` if `n ≡ 5 (mod 8)`, if `n ≡ 19 (mod 24)`, or if a prime `p` divides `n`
to an odd power, where `p ≡ 2 (mod 3)` when `n ≡ 1 (mod 4)` and `p ≡ 5` or `7 (mod 12)` when
`n ≡ 3 (mod 4)`; and `k*(n) ≤ n − 4` if `n ≡ 7 (mod 8)` or `n ≡ 13, 17` or `21 (mod 24)`.  (The paper
states it for odd `n`; the first statement also holds for even `n`, and the cases of the other two
contain odd numbers only.) -/
theorem theorem1_odd {n : ℕ} (hn : 3 ≤ n) :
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

end OLH
