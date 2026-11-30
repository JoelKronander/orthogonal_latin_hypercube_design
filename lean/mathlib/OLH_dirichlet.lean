import Mathlib.NumberTheory.LSeries.PrimesInAP
import OLH_growth

/-!
# Theorem 6 without a hypothesis

`OLH_growth.lean` proves that the number of orthogonal columns grows without bound along the odd run
sizes, from the hypothesis `DirichletTwoPowers`: every odd residue class modulo a power of 2 contains
arbitrarily large primes.  Mathlib has Dirichlet's theorem
(`Nat.forall_exists_prime_gt_and_eq_mod` in `Mathlib/NumberTheory/LSeries/PrimesInAP.lean`), so the
hypothesis can be discharged.  This is the only file of the project that imports Mathlib.
-/

namespace OLH

/-- A prime number in the sense of Mathlib is prime in the sense of `OLH_cube.lean`. -/
theorem isPrime_of_nat_prime {p : ℕ} (hp : p.Prime) : IsPrime p :=
  ⟨hp.two_le, fun _ hd => (Nat.dvd_prime hp).mp hd⟩

/-- Dirichlet's theorem for the moduli `2 ^ k`, from Mathlib. -/
theorem dirichletTwoPowers : DirichletTwoPowers := by
  intro k a bound ha
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  have hcop : Nat.Coprime a (2 ^ k) :=
    Nat.Coprime.pow_right k
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)))
  have hunit : IsUnit ((a : ℕ) : ZMod (2 ^ k)) := (ZMod.isUnit_iff_coprime a (2 ^ k)).mpr hcop
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit bound
  exact ⟨p, isPrime_of_nat_prime hp, Nat.le_of_lt hgt,
    (ZMod.natCast_eq_natCast_iff' p a (2 ^ k)).mp hmod⟩

/-- **Theorem 6 with no hypothesis**: for every `K`, every sufficiently large odd run size has an
orthogonal Latin hypercube with `K` columns. -/
theorem growth_odd_unconditional (K : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n % 2 = 1 → n₀ ≤ n → ∃ D : List (List Int), IsOLH n K D :=
  growth_odd dirichletTwoPowers K

end OLH

#check @OLH.growth_odd_unconditional
#print axioms OLH.growth_odd_unconditional
