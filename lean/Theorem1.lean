import Theorem1.Criterion
import Theorem1.FourDividesN
import Theorem1.SumOfTwoSquares
import Theorem1.MultiplesOfFour
import Theorem1.Rational
import Theorem1.SaturatedOdd

/-!
# Section 3 of the paper: Theorem 1 and the completion lemma

**Theorem 1.**  If 4 divides `n`, then `k*(n) ≤ n − 2`, and a design with `n − 2` columns can exist only
if `3(n² − 1)` is a sum of two squares (`theorem1`).

The proofs are those of Section 3.

* The completion lemma (`completion_lemma`; `Theorem1/Completion.lean`): Lagrange's theorem on sums of
  four squares, four mutually orthogonal vectors of squared length `S` on every block of four
  coordinates, and reflections that turn them onto the columns one at a time.  The paper prints it for
  multiples of 4; the Lean statement is for `n = 4M + r`, and the printed lemma is the case `r = 0`.
* Theorem 1: `Theorem1/FourDividesN.lean` and `Theorem1/SumOfTwoSquares.lean`.
* Which multiples of 4 allow `n − 2` columns: `theorem1_mod_twelve` (`Theorem1/MultiplesOfFour.lean`),
  `sum_of_two_squares_equivalent`, and the remarks in `Theorem1/Criterion.lean`.

The completion lemma uses of a design only that its columns are mutually orthogonal, have squared
length `S` and sum to zero, and for such vectors the condition of Theorem 1 is also sufficient
(`Theorem1/Rational.lean`); `Remarks.lean` states both.

For odd `n` the lemma has a form with `r = 1` or `r = 3` coordinate vectors, and it gives upper bounds
for odd run sizes.  The paper does not print them; they are in `OddBounds.lean`.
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
equation of the lemma: `n` is a sum of `r` squares plus `S` times a sum of `4M − k` squares, the squares
of the coefficients of the all-ones vector in the basis vectors that are not columns.  For `r = 0`, the
case that the paper prints, the squares of the `n − k` coefficients add up to `n/S`. -/
theorem completion_lemma {n k r M : ℕ} (hn : 2 ≤ n) (hM : n = 4 * M + r) (hk : k ≤ 4 * M)
    {rows : List (List Int)} (h : IsOLH n k rows) :
    ∃ c : ℕ → ℚ, OLHCancel.wdot ((OLHDist.colN n : ℤ) : ℚ) r (r + 4 * M - k) c c
      = ((OLHDist.colN n : ℤ) : ℚ) * n :=
  OLHCancel.completion hn hM hk h

/-- **Theorem 1.**  Let 4 divide `n`.  Then `k*(n) ≤ n − 2`, and an orthogonal Latin hypercube with `n`
runs and `n − 2` columns can exist only if `3(n² − 1)` is a sum of two squares. -/
theorem theorem1 {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) :
    ColsLe n (n - 2) ∧ (HasOLH n (n - 2) → ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2) := by
  refine ⟨?_, fun h => ?_⟩
  · apply colsLe_of_not_has
    have e : n - 2 + 1 = n - 1 := by omega
    rw [e]
    rintro ⟨D, hD⟩
    exact OLHCancel.no_saturated_of_four_dvd (by omega) h4 hD
  · obtain ⟨D, hD⟩ := h
    exact sq_add_sq_of_four_dvd n (by omega) h4 D hD

/-! ## Which multiples of 4 allow `n − 2` columns -/

/-- **Sums of two squares, the equivalent conditions.**  A positive integer `N` is a sum of two squares
exactly when every prime `q ≡ 3 (mod 4)` divides it to an even power, and exactly when
`x² + y² = N z²` has an integer solution with `z ≠ 0`. -/
theorem sum_of_two_squares_equivalent (N : ℕ) (hN : 0 < N) :
    ((∃ a b : ℕ, N = a ^ 2 + b ^ 2) ↔ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (multiplicity q N)) ∧
    ((∃ a b : ℕ, N = a ^ 2 + b ^ 2) ↔ ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = (N : ℤ) * (z * z)) :=
  ⟨sq_add_sq_iff_even N, (law_iff_sq_add_sq N hN).symm⟩

/-- **The classes modulo 12.**  `k*(n) ≤ n − 3` for every `n ≡ 0` or `8 (mod 12)`. -/
theorem theorem1_mod_twelve {n : ℕ} (hn : 4 ≤ n) (h : n % 12 = 0 ∨ n % 12 = 8) :
    ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e : n - 3 + 1 = n - 2 := by omega
  rw [e] at hD
  exact no_olh_zero_or_eight_mod_twelve hn h D hD

end OLH
