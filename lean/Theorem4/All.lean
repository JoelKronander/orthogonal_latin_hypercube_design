import Theorem4.Dirichlet
import Theorem4.Rate

/-!
# Theorem 4 (a)

For every `K`, every sufficiently large run size that is not congruent to 2 modulo 4 has an
orthogonal Latin hypercube with `K` columns.  Odd run sizes: `growth_odd_unconditional`, with
Dirichlet's theorem from Mathlib.  Multiples of 4: Theorem 4 (c) (`growth_four_rate`).
-/

namespace OLHTour

open OLH

/-- **Theorem 4 (a).** -/
theorem growth_all_unconditional (K : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n % 4 ≠ 2 → n₀ ≤ n → ∃ D : List (List ℤ), IsOLH n K D := by
  obtain ⟨a, ha⟩ := growth_odd_unconditional K
  refine ⟨max a (1296 * (K + 2) ^ 3), fun n hn hle => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
  · exact exists_fewer (by omega)
      (growth_four_rate (K + 2) (by omega) n (by omega) (le_trans (le_max_right _ _) hle))
  · exact ha n h0 (le_trans (le_max_left _ _) hle)

end OLHTour
