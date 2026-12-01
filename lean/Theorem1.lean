import Theorem1.Criterion
import Theorem1.ThreeSquares
import Theorem1.FiveModEight
import Theorem1.ClassesMod24
import Theorem1.NineteenMod24
import Theorem1.SaturatedOdd

/-!
# Theorem 1 (upper bounds) and Proposition 5

**Theorem 1.** (a) Let `n` be divisible by 4.  Then `k*(n) ≤ n − 2`.  If an orthogonal Latin hypercube
with `n` runs and `n − 2` columns exists, then `3(n² − 1)` is a sum of two squares.  Equivalent
conditions are that every prime `p ≡ 3 (mod 4)` divides `3(n² − 1)` to an even power, and that the
equation `x² + y² = 3(n² − 1)z²` has an integer solution with `z ≠ 0`.  In particular `k*(n) ≤ n − 3`
for every `n ≡ 0` or `8 (mod 12)`.

(b) Let `n ≥ 3` be odd.  Then `k*(n) ≤ n − 2` unless `n` is a perfect square that is not divisible by
3.  Moreover `k*(n) ≤ n − 3` if `n ≡ 5 (mod 8)` or `n ≡ 19 (mod 24)`, and `k*(n) ≤ n − 4` if
`n ≡ 7 (mod 8)` or `n ≡ 13, 17` or `21 (mod 24)`.

The proofs are those of the paper, and Theorem 1 does not use Proposition 5.  The condition of (a)
is proved as in Section 3, with Lagrange's theorem on sums of four squares, reflections, and the
theorem on sums of two squares from Mathlib (`Theorem1/Cancellation.lean`,
`Theorem1/SumOfTwoSquares.lean`).  In part (b), the statement on `n − 1` columns is proved with the
determinant of the columns and the all-ones vector (`Theorem1/SaturatedOdd.lean`), and the classes
`n ≡ 7 (mod 8)`, `n ≡ 5 (mod 8)`, `n ≡ 13, 17, 21 (mod 24)` and `n ≡ 19 (mod 24)` by the cancellation of
(a) and a descent (`Theorem1/ThreeSquares.lean`, `Theorem1/FiveModEight.lean`,
`Theorem1/ClassesMod24.lean`, `Theorem1/NineteenMod24.lean`).  None of these files imports the Hilbert
symbol.  Proposition 5 (the invariants of rational quadratic forms) is proved with the p-adic Hilbert
symbol from the five ATLAS files in `MathlibExt/`; it is used for three more run sizes
(`Theorem1/OddRunSizes.lean`).  The files are in `Theorem1/`.
-/

namespace OLH

open OLHForms

/-- The bound of Section 3 that needs no theorem: a design with `n ≥ 2` runs has at most `n − 1`
columns. -/
theorem cols_le_pred {n : ℕ} (hn : 2 ≤ n) : ColsLe n (n - 1) := by
  intro j D hD
  have := cols_lt_runs hD hn
  omega

/-- The Hilbert symbol `hilb p a b`, from which `Rp` is built, is the symbol `(a, b)_p` of Appendix B:
for non-zero `p`-adic numbers `a` and `b` it is `1` exactly when `a x² + b y² = z²` has a non-zero
solution. -/
theorem hilbert_symbol {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilb p a b = 1 ↔
      ∃ z x y : ℚ_[p], ¬ (z = 0 ∧ x = 0 ∧ y = 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 :=
  hilb_eq_one_iff ha hb

/-- **Proposition 5** (Appendix B).  `colN n` is the squared length `S = n(n² − 1)/3` of a column, and
`Rp p n k` is the quantity `R_p` of the paper, a product of Hilbert symbols.  If an OLH(n, k) exists,
then: for `k = n − 1`, `n S^k` is the square of a rational number and `R_p = 1` for every prime `p`;
for `k = n − 2`, `R_p = 1` for every `p`; for `k = n − 3`, `R_p = 1` for every `p` for which `−n S^k`
is a square in the `p`-adic numbers. -/
theorem proposition5 {n k : ℕ} {rows : List (List Int)} (hd : OLH.IsOLH n k rows) (hn : 2 ≤ n) :
    (k + 1 = n → IsSquare ((n : ℚ) * ((OLHDist.colN n : ℤ) : ℚ) ^ k)) ∧
    ∀ (p : ℕ) [Fact p.Prime],
      (k + 1 = n → Rp p n k = 1) ∧
      (k + 2 = n → Rp p n k = 1) ∧
      (k + 3 = n → IsSquare (-((n : ℚ_[p]) * ((OLHDist.colN n : ℤ) : ℚ_[p]) ^ k)) →
        Rp p n k = 1) :=
  hasse_condition hd hn

/-- **Theorem 1 (a), the bound.**  If 4 divides `n`, then `k*(n) ≤ n − 2`. -/
theorem theorem1_a {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) : ColsLe n (n - 2) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e : n - 2 + 1 = n - 1 := by omega
  rw [e] at hD
  exact no_saturated_of_four_dvd n (by omega) h4 D hD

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
divisible by 3; `k*(n) ≤ n − 3` if `n ≡ 5 (mod 8)` or `n ≡ 19 (mod 24)`; and `k*(n) ≤ n − 4` if
`n ≡ 7 (mod 8)` or `n ≡ 13, 17` or `21 (mod 24)`.  (The paper states it for odd `n`; the first
statement also holds for even `n`, and the classes in the other two contain odd numbers only.) -/
theorem theorem1_b {n : ℕ} (hn : 3 ≤ n) :
    (¬ (n % 3 ≠ 0 ∧ ∃ m, n = m * m) → ColsLe n (n - 2)) ∧
    ((n % 8 = 5 ∨ n % 24 = 19) → ColsLe n (n - 3)) ∧
    ((n % 8 = 7 ∨ n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 21) → ColsLe n (n - 4)) := by
  refine ⟨fun hsq => ?_, fun h => ?_, fun h => ?_⟩
  · apply colsLe_of_not_has
    rintro ⟨D, hD⟩
    have e : n - 2 + 1 = n - 1 := by omega
    rw [e] at hD
    obtain ⟨_, h3, m, hm⟩ := saturated_only_odd_square hn D hD
    exact hsq ⟨h3, m, hm⟩
  · apply colsLe_of_not_has
    rintro ⟨D, hD⟩
    have e : n - 3 + 1 = n - 2 := by omega
    rw [e] at hD
    rcases h with h | h
    · exact OLHCancel.no_olh_five_mod_eight_two h D hD
    · exact OLHCancel.no_olh_nineteen_two h D hD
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
