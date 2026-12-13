import Theorem1
import Theorem1.OddRunSizes
import Theorem1.OddCases
import Theorem1.SaturatedOdd

/-!
# Upper bounds for odd run sizes (proved here, not printed in the paper)

The paper prints the completion lemma and Theorem 1 for multiples of 4.  For odd `n` the lemma has a
form with one or three coordinate vectors, and it gives the upper bounds of this file.  Section 4.1 of
the paper says in one sentence that `k*(13) = 9`, `k*(29) = 26`, `k*(33) = 30` and `k*(53) = 50`; the
upper bounds are here (`four_odd_run_sizes`), and the four designs are files of `../designs`, checked by
`check_designs.py`.

* `n ≡ 5 (mod 8)`: `k*(n) ≤ n − 3`, from the squares modulo 8 and 4 (`five_mod_eight_bound`).
* 13 runs: `k*(13) ≤ 9`, from the squares modulo 7 (`thirteen_runs_bound`).
* 33 runs: `k*(33) ≤ 30`, from the squares modulo 3 (`thirty_three_runs_bound`).

These three proofs are in `Theorem1/OddCases.lean`; until 12 December 2026 they were printed in
Section 3.  The rest of the file has conditions for every odd run size: for `n ≡ 1` and
`n ≡ 3 (mod 4)`, a condition that is necessary for a design with at least `n − 1`, `n − 2` or `n − 3`
columns (`odd_table`), and the bounds in residue classes that follow (`odd_classes`).  Until
11 December 2026 this table was Theorem 1 of the paper.

| Columns | `n ≡ 1 (mod 4)` | `n ≡ 3 (mod 4)` |
|---|---|---|
| `k ≥ n − 1` | `n` is a square not divisible by 3 | impossible |
| `k ≥ n − 2` | no `p ≡ 2 (mod 3)` | no `p ≡ 5` or `7 (mod 12)` |
| `k ≥ n − 3` | `M ∈ Σ₂` | `n ≡ 3 (mod 8)` |

Here `Σ₂` is the set of sums of two squares, `M = (n + 1) / gcd(n + 1, 3)`, and `p` is any prime that
divides `n` to an odd power.

* `n − 1` columns: a determinant, and the inner products of two runs (`Theorem1/SaturatedOdd.lean`,
  `Theorem1/Saturated.lean`).
* The parity test (`parity_test` in `Theorem1/Parity.lean`): if `u` is not a square modulo `p`, the
  power of `p` in `x² − u y²` is even.
* `n ≡ 1 (mod 4)`: the cell `M ∈ Σ₂` (`Theorem1/PrimeDividesNPlusOne.lean`) and the primes
  `p ≡ 2 (mod 3)` (`Theorem1/PrimeDividesN.lean`).
* `n ≡ 3 (mod 4)`: the completion lemma with three coordinate vectors (`completion_lemma_pair`), three
  squares (`Theorem1/ThreeSquares.lean`), and the primes `p ≡ 5, 7 (mod 12)` by an argument with three
  vectors of a plane (`Theorem1/Parity.lean`, `Theorem1/PrimeDividesN.lean`).
* The classes 19 modulo 24: `Theorem1/Classes.lean`.

`TighterBounds.lean` has bounds beyond this table.
-/

namespace OLH

open OLHForms OLHDist

/-! ## The three bounds behind the four exact values -/

/-- **`n ≡ 5 (mod 8)`.**  `k*(n) ≤ n − 3`. -/
theorem five_mod_eight_bound {n : ℕ} (h8 : n % 8 = 5) : ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e : n - 3 + 1 = n - 2 := by omega
  rw [e] at hD
  exact OLHCancel.no_olh_five_mod_eight_two h8 D hD

/-- **13 runs.**  `k*(13) ≤ 9`. -/
theorem thirteen_runs_bound : ColsLe 13 9 :=
  colsLe_of_not_has (fun ⟨D, hD⟩ => OLHCancel.no_olh_thirteen_ten D hD)

/-- **33 runs.**  `k*(33) ≤ 30`. -/
theorem thirty_three_runs_bound : ColsLe 33 30 :=
  colsLe_of_not_has (fun ⟨D, hD⟩ => OLHCancel.no_olh_thirty_three D hD)

/-- **The four odd run sizes of Section 4.1.**  `k*(13) ≤ 9`, `k*(29) ≤ 26`, `k*(33) ≤ 30` and
`k*(53) ≤ 50`.  The designs that attain these bounds are checked by a program
(`../designs/check_designs.py`). -/
theorem four_odd_run_sizes : ColsLe 13 9 ∧ ColsLe 29 26 ∧ ColsLe 33 30 ∧ ColsLe 53 50 :=
  ⟨thirteen_runs_bound, five_mod_eight_bound (n := 29) (by norm_num), thirty_three_runs_bound,
   five_mod_eight_bound (n := 53) (by norm_num)⟩

/-! ## Conditions for every odd run size -/

/-- **Completion lemma**, for `n = 4M + 3` and `n − 2` columns: the all-ones vector and the column that
is left are combinations of the three basis vectors of squared length 1, and their coefficients are
two orthogonal vectors `g` and `g'` of `ℚ³` with `g · g = n` and `g' · g' = S`. -/
theorem completion_lemma_pair {n M : ℕ} (hn : 2 ≤ n) (hM : n = 4 * M + 3)
    {rows : List (List Int)} (h : IsOLH n (4 * M + 1) rows) :
    ∃ g g' : ℕ → ℚ, OLHCancel.dot 3 g g = (n : ℚ) ∧
      OLHCancel.dot 3 g' g' = ((OLHDist.colN n : ℤ) : ℚ) ∧ OLHCancel.dot 3 g g' = 0 :=
  OLHCancel.completion_pair hn hM h

/-- **The table for odd `n`.**  Let `n ≥ 3`.  A design with at least `n − j` columns gives one with
exactly `n − j` columns (`exists_fewer`), so the row `k ≥ n − j` of the table is stated for
`HasOLH n (n − j)`.

* `n ≡ 1 (mod 4)`: `n − 1` columns only if `n` is a square and 3 does not divide `n`; `n − 2` columns
  only if no prime `p ≡ 2 (mod 3)` divides `n` to an odd power; `n − 3` columns only if
  `M = (n + 1) / gcd(n + 1, 3)` is a sum of two squares.
* `n ≡ 3 (mod 4)`: `n − 1` columns are impossible; `n − 2` columns only if no prime `p ≡ 5` or
  `7 (mod 12)` divides `n` to an odd power; `n − 3` columns only if `n ≡ 3 (mod 8)`. -/
theorem odd_table {n : ℕ} (hn : 3 ≤ n) :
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
  refine ⟨fun h4 => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun h4 => ⟨?_, fun h => ?_, fun h => ?_⟩⟩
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

/-- **The bounds in residue classes.**  Let `n ≥ 3`.  Then `k*(n) ≤ n − 2` unless `n` is a perfect square that is not
divisible by 3; `k*(n) ≤ n − 3` if `n ≡ 5 (mod 8)`, if `n ≡ 19 (mod 24)`, or if a prime `p` divides `n`
to an odd power, where `p ≡ 2 (mod 3)` when `n ≡ 1 (mod 4)` and `p ≡ 5` or `7 (mod 12)` when
`n ≡ 3 (mod 4)`; and `k*(n) ≤ n − 4` if `n ≡ 7 (mod 8)` or `n ≡ 13, 17` or `21 (mod 24)`.  (The first statement also holds for even `n`, and the cases of the other two contain odd numbers
only.) -/
theorem odd_classes {n : ℕ} (hn : 3 ≤ n) :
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

/-- **The cell `M ∈ Σ₂` of the table, one prime.**  Let `n ≡ 1 (mod 4)` and
`n ≥ 5`.  If a prime `q ≡ 3 (mod 4)` divides `n + 1` and divides the squared length `S` of a column to
an odd power, then `k*(n) ≤ n − 4`.  In the classes `n ≡ 13, 17, 21 (mod 24)` such a
prime exists for every `n`. -/
theorem prime_divisor_bound {n q e : ℕ} {T : ℤ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) (hq : q.Prime)
    (hq4 : q % 4 = 3) (hqn : q ∣ n + 1) (hS : colN n = (q : ℤ) ^ (2 * e + 1) * T)
    (hT : ¬ (q : ℤ) ∣ T) : ColsLe n (n - 4) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 4 + 1 = n - 3 := by omega
  rw [e1] at hD
  obtain ⟨X1, X2, Y, W, hW, hrep⟩ := OLHCancel.rep_three_cols h4 hn5 D hD
  rw [hS] at hrep
  have hqn' : (q : ℤ) ∣ (n : ℤ) + 1 := by
    have := Int.natCast_dvd_natCast.mpr hqn
    push_cast at this
    exact this
  exact OLHCancel.no_rep_prime hq hq4 hqn' hT e X1 X2 Y W hW hrep

/-- For example `k*(125) ≤ 121`, with `q = 3`: `S = 651000 = 3 · 217000`.  The residue classes
(`odd_classes`) give 122. -/
theorem prime_divisor_125 : ColsLe 125 121 := by
  have h3 := three_colN 125
  have hS : colN 125 = (3 : ℤ) ^ (2 * 0 + 1) * 217000 := by
    norm_num at h3 ⊢
    omega
  exact prime_divisor_bound (n := 125) (q := 3) (e := 0) (T := 217000) (by norm_num) (by norm_num)
    Nat.prime_three (by norm_num) (by norm_num) (by exact_mod_cast hS) (by norm_num)

end OLH
