import OLH_dirichlet
import OLH_rate

/-!
# Corollary 4 with no hypothesis

For every `K`, every sufficiently large run size that is not congruent to 2 modulo 4 has an
orthogonal Latin hypercube with `K` columns.  Odd run sizes: Theorem 6
(`growth_odd_unconditional`, with Dirichlet's theorem from Mathlib).  Multiples of 4:
Theorem 7 (b) (`growth_four_rate`).

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHTour

open OLH

/-- **Corollary 4.** -/
theorem growth_all_unconditional (K : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n % 4 ≠ 2 → n₀ ≤ n → ∃ D : List (List ℤ), IsOLH n K D := by
  obtain ⟨a, ha⟩ := growth_odd_unconditional K
  refine ⟨max a (1296 * (K + 2) ^ 3), fun n hn hle => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
  · exact exists_fewer (by omega)
      (growth_four_rate (K + 2) (by omega) n (by omega) (le_trans (le_max_right _ _) hle))
  · exact ha n h0 (le_trans (le_max_left _ _) hle)

end OLHTour
