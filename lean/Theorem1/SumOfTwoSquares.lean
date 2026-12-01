import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Theorem1.MultiplesOfFour

/-!
# Theorem 1 (a): the proof of Section 3 of the paper

Let 4 divide `n`, and suppose an orthogonal Latin hypercube with `n` runs and `n − 2` columns exists.
By Proposition 5 (`hasse_condition`), `R_p = +1` for every prime `p`, and for these `n` and `k = n − 2`
the quantity `R_p` is the Hilbert symbol `(3(n² − 1), −1)_p`.  A prime `q ≡ 3 (mod 4)` that divides
`3(n² − 1)` to an odd power gives `R_q = −1` (`no_olh_of_prime_odd_power` in
`Theorem1/MultiplesOfFour.lean`).  So

* `even_multiplicity_of_olh`: every prime `q ≡ 3 (mod 4)` divides `3(n² − 1)` to an even power;
* `sq_add_sq_of_four_dvd_hasse`: `3(n² − 1)` is a sum of two squares, by the theorem on sums of two
  squares (`Nat.eq_sq_add_sq_iff` of Mathlib).
-/

namespace OLHForms

/-- If 4 divides `n` and an OLH(n, n - 2) exists, every prime `q ≡ 3 (mod 4)` divides `3 (n² - 1)` to
an even power. -/
theorem even_multiplicity_of_olh {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) (rows : List (List Int))
    (h : OLH.IsOLH n (n - 2) rows) {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) :
    Even (multiplicity q (3 * (n * n - 1))) := by
  have hN0 : 3 * (n * n - 1) ≠ 0 := by
    have : 16 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  obtain ⟨e, w, hw, hNw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 q hq.ne_one
  have hval : multiplicity q (3 * (n * n - 1)) = e := by
    rw [hNw]
    apply multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl)
    rw [pow_succ]
    intro hd
    exact hw (Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos e) hd)
  rw [hval]
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨f, rfl⟩ := hodd
  exact no_olh_of_prime_odd_power hn h4 hq hq4 hNw hw rows h

/-- **Theorem 1 (a).**  If 4 divides `n` and an orthogonal Latin hypercube with
`n` runs and `n - 2` columns exists, then `3 (n² - 1)` is a sum of two squares. -/
theorem sq_add_sq_of_four_dvd_hasse {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) (rows : List (List Int))
    (h : OLH.IsOLH n (n - 2) rows) : ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  simp only [Nat.padicValNat_def]
  intro q hq h3
  exact even_multiplicity_of_olh hn h4 rows h (Nat.prime_of_mem_primeFactors hq) h3

end OLHForms
