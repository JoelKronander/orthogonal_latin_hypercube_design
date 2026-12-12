import OddBounds
import Theorem1.PrimeDividesNMinusOne
import Theorem5.TwoClasses

/-!
# Upper bounds for odd run sizes beyond the table of `OddBounds.lean`

The table of conditions for odd run sizes, with its case of a prime that divides `n` to an odd power, is
in `OddBounds.lean` and `Theorem1/PrimeDividesN.lean`.  This file has further bounds.  Neither is in the
paper.  The bounds here are sharper than the table at 9, 81, 99, 153, 369, 419, 507 and 659 runs.

Together with `Theorem1.lean`, `OddBounds.lean` and `prime_divisor_bound`, the rules of Parts 1 and 2 give, at every
run size up to 5000 that is not 2 modulo 4, exactly the bound that rational quadratic forms give (the
Hasse–Minkowski theorem).  This is a computation, not a theorem of these files, and it is not known here
for all `n`: `../programs/upper_bounds/rational_bound.py`.

1. **The prime 3 in the place of the prime `p ≥ 5` of the table, and primes `q ≡ 3 (mod 4)` dividing `n − 1`, `k = n − 2`:**
   - `colsLe_one_mod_four_three`: if `n ≡ 1 (mod 4)`, `n = 3^(2t+1) * n₀` with `n₀ ≡ 2 (mod 3)`,
     then `ColsLe n (n - 3)` (gives `ColsLe 33 30`, `ColsLe 105 102`, `ColsLe 177 174`, …);
   - `colsLe_three_mod_four_three`: if `n ≡ 3 (mod 4)`, `n = 3^(2t+1) * n₀` with `n₀ ≡ 2 (mod 3)`,
     then `ColsLe n (n - 3)` (gives `ColsLe 51 48`, `ColsLe 123 120`, `ColsLe 195 192`, …);
   - `colsLe_three_mod_four_sub_prime`: if `n ≡ 3 (mod 4)` and a prime `q ≡ 3 (mod 4)` divides `n − 1`
     and divides `S` to an odd power, then `ColsLe n (n - 3)` (generalizes `n ≡ 19 (mod 24)` from
     `q = 3` to all `q ≡ 3 (mod 4)`, giving `ColsLe 419 416`, `ColsLe 507 504`, `ColsLe 659 656`, …).

2. **`n ≡ 1 (mod 4)`, `k = n − 3`:**
   - `colsLe_one_mod_four_three_even`: if `n ≡ 1 (mod 4)`, `n = 3^(2t) * n₀` with `t ≥ 1` and
     `n₀ ≡ 2 (mod 3)`, then `ColsLe n (n - 4)` (gives `ColsLe 153 149` and `ColsLe 369 365`).

3. **3-adic integral complement obstruction for `k = n − 2`:**
   - `colsLe_three_adic_integral`: for every odd `n = 3^(2t) * n₀` (`t ≥ 1`, `3 ∤ n₀`), no integer
     `OLH(n, n - 2)` exists even when rational orthogonal matrices exist over `ℚ`
     (gives `ColsLe 9 6`, `ColsLe 81 78`, `ColsLe 99 96`, `ColsLe 171 168`, …).

4. The bounds for single run sizes (up to 200, plus the first new cases at 369, 419, 507 and 659).
-/

open Finset

namespace OLH

open OLHDist OLHCancel

/-! ## Helper -/

/-- If `(p : ℤ) ^ a * u = (p : ℤ) ^ b * v` with `p` prime and `p ∤ u`, `p ∤ v`, then `a = b`. -/
private theorem prime_pow_eq_of_mul {p : ℕ} (hp : p.Prime) {a b : ℕ} {u v : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v)
    (heq : (p : ℤ) ^ a * u = (p : ℤ) ^ b * v) : a = b := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (p : ℤ) ^ (a + 1) ∣ (p : ℤ) ^ a * u := by
      rw [heq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) v
    rw [pow_succ] at h1
    exact hu ((mul_dvd_mul_iff_left (pow_ne_zero a hp0)).mp h1)
  · have h1 : (p : ℤ) ^ (b + 1) ∣ (p : ℤ) ^ b * v := by
      rw [← heq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) u
    rw [pow_succ] at h1
    exact hv ((mul_dvd_mul_iff_left (pow_ne_zero b hp0)).mp h1)

/-! ## Part 1: the prime 3, `n ≡ 1 (mod 4)`, `k = n − 2` -/

/-- **The prime 3, `n ≡ 1 (mod 4)`:** If `n ≡ 1 (mod 4)`, `n ≥ 5`, and `n = 3^(2t+1) * n₀` with `n₀ ≡ 2 (mod 3)`,
then `k*(n) ≤ n − 3`.  (In particular `k*(33) ≤ 30`, settling `k*(33) = 30`.) -/
theorem colsLe_one_mod_four_three {n t n₀ : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n)
    (hn : n = 3 ^ (2 * t + 1) * n₀) (hn0 : n₀ % 3 = 2) : ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 3 + 1 = n - 2 := by omega
  rw [e1] at hD
  obtain ⟨X, Y, W, hW, hrep⟩ := rep_two_cols h4 hn5 D hD
  have h3 := three_colN n
  have hS : colN n = (3 : ℤ) ^ (2 * t) * ((n₀ : ℤ) * ((n : ℤ) * (n : ℤ) - 1)) := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    rw [h3]
    have hnZ : (n : ℤ) = (3 : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) := by exact_mod_cast hn
    rw [hnZ]; ring
  set S₀ : ℤ := (n₀ : ℤ) * ((n : ℤ) * (n : ℤ) - 1)
  have h3n : (3 : ℤ) ∣ (n : ℤ) := by
    have hnZ : (n : ℤ) = (3 : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) := by exact_mod_cast hn
    rw [hnZ]; exact Dvd.intro ((3 : ℤ) ^ (2 * t) * (n₀ : ℤ)) (by ring)
  have hS0mod : S₀ % 3 = 1 := by
    obtain ⟨q, hq⟩ := h3n
    have hn0Z : (n₀ : ℤ) % 3 = 2 := by exact_mod_cast hn0
    have : S₀ = 3 * ((n₀ : ℤ) * (3 * q * q)) - (n₀ : ℤ) := by simp only [S₀]; rw [hq]; ring
    rw [this]; omega
  -- Rewrite: Y² + S₀ (3^t X)² = 3^(2t+1) n₀ W².
  -- LHS has even 3-adic valuation; RHS has odd 3-adic valuation!
  have hEq : (-S₀) * (((3 : ℤ) ^ t * X) * ((3 : ℤ) ^ t * X)) - Y * Y
      = -((3 : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) * (W * W)) := by
    have hnZ : (n : ℤ) = (3 : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) := by exact_mod_cast hn
    rw [hS, hnZ] at hrep
    linear_combination -hrep
  have hc3 : (3 : ℤ) ∣ (-S₀) + 1 := by omega
  have hne : (3 : ℤ) ^ t * X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h1, h2⟩ := hboth
    rw [h1, h2] at hEq
    have hRHS0 : (3 : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) * (W * W) = 0 := by linarith
    have hn0pos : (n₀ : ℤ) ≠ 0 := by omega
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn0pos) (mul_ne_zero hW hW) hRHS0
  obtain ⟨m, hm1, hm2⟩ := even_val Nat.prime_three (by norm_num) hc3 _ _ _ rfl hne
  rw [hEq, dvd_neg] at hm1 hm2
  obtain ⟨vW, W₀, hW₀, hWeq⟩ := exists_prime_pow_mul Nat.prime_three _ W rfl hW
  have hnd : ¬ (3 : ℤ) ∣ (n₀ : ℤ) * (W₀ * W₀) := by
    have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
    intro hdiv
    rcases hp3.dvd_or_dvd hdiv with h1 | h2
    · omega
    · exact (hp3.dvd_or_dvd h2).elim hW₀ hW₀
  have hRHSfac : (3 : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) * (W * W)
      = (3 : ℤ) ^ (2 * t + 1 + 2 * vW) * ((n₀ : ℤ) * (W₀ * W₀)) := by
    rw [hWeq]; ring
  rw [hRHSfac] at hm1 hm2
  have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hle : 2 * m ≤ 2 * t + 1 + 2 * vW := by
    by_contra hgt
    have hd : (3 : ℤ) ^ (2 * t + 1 + 2 * vW + 1) ∣
        (3 : ℤ) ^ (2 * t + 1 + 2 * vW) * ((n₀ : ℤ) * (W₀ * W₀)) :=
      dvd_trans (pow_dvd_pow _ (by omega)) hm1
    rw [pow_succ] at hd
    exact hnd ((mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).mp hd)
  have hlt : 2 * m < 2 * t + 1 + 2 * vW := by omega
  exact hm2 (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

/-! ## Part 1, continued: the prime 3, `n ≡ 3 (mod 4)`, `k = n − 2` -/

/-- Descent for `n ≡ 3 (mod 4)` with `n = 3 n₀`, `S = S₀ ≡ 1 (mod 3)`:
`G_i² + S₀(A_i² + 3 n₀ B_i²) = 3 n₀ S₀² W²` and `A₀² + A₁² + A₂² = 3 n₀ S₀ W²` have no solution with `W ≠ 0`. -/
private theorem no_rep_three_mod_four_three {n₀ S₀ : ℤ} (hn₀ : ¬ (3 : ℤ) ∣ n₀) (hS₀ : S₀ % 3 = 1) :
    ∀ (m : ℕ) (A B G : Fin 3 → ℤ) (W : ℤ), W.natAbs = m → W ≠ 0 →
      (∀ i, G i * G i + S₀ * (A i * A i + 3 * n₀ * (B i * B i)) = 3 * n₀ * S₀ * S₀ * (W * W)) →
      A 0 * A 0 + A 1 * A 1 + A 2 * A 2 = 3 * n₀ * S₀ * (W * W) → False := by
  have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have h3S0 : ¬ (3 : ℤ) ∣ S₀ := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A B G W hm hW hE hF
    have hGA : ∀ i, (3 : ℤ) ∣ G i ∧ (3 : ℤ) ∣ A i := by
      intro i
      apply dvd_of_dvd_sq_add_sq Nat.prime_three (by norm_num)
      have h1 : (3 : ℤ) ∣ G i * G i + S₀ * (A i * A i) :=
        ⟨n₀ * S₀ * S₀ * (W * W) - S₀ * n₀ * (B i * B i), by linear_combination hE i⟩
      obtain ⟨u, hu⟩ := h1
      have : S₀ - 1 = 3 * (S₀ / 3) := by omega
      exact ⟨u - (S₀ / 3) * (A i * A i), by linear_combination hu - (A i * A i) * this⟩
    choose G' hG' using fun i => (hGA i).1
    choose A' hA' using fun i => (hGA i).2
    have hWd : (3 : ℤ) ∣ W := by
      have h1 : n₀ * S₀ * (W * W) = 3 * (A' 0 * A' 0 + A' 1 * A' 1 + A' 2 * A' 2) := by
        apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
        rw [hA' 0, hA' 1, hA' 2] at hF
        linear_combination -hF
      have h2 := (hp3.dvd_or_dvd ⟨_, h1⟩).resolve_left (fun h => (hp3.dvd_or_dvd h).elim hn₀ h3S0)
      exact (hp3.dvd_or_dvd h2).elim id id
    obtain ⟨W', rfl⟩ := hWd
    have hBd : ∀ i, (3 : ℤ) ∣ B i := by
      intro i
      have h0 := hE i
      rw [hG' i, hA' i] at h0
      have h1 : S₀ * n₀ * (B i * B i) = 3 * (3 * n₀ * S₀ * S₀ * (W' * W') - G' i * G' i - S₀ * (A' i * A' i)) := by
        apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
        linear_combination h0
      have h2 := (hp3.dvd_or_dvd ⟨_, h1⟩).resolve_left (fun h => (hp3.dvd_or_dvd h).elim h3S0 hn₀)
      exact (hp3.dvd_or_dvd h2).elim id id
    choose B' hB' using hBd
    have hW' : W' ≠ 0 := by rintro rfl; exact hW (by simp)
    have hlt : W'.natAbs < m := by
      rw [← hm, Int.natAbs_mul]; change W'.natAbs < 3 * W'.natAbs; have := Int.natAbs_pos.mpr hW'; omega
    refine ih _ hlt A' B' G' W' rfl hW' ?_ ?_
    · intro i
      apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
      have h0 := hE i
      rw [hG' i, hA' i, hB' i] at h0
      linear_combination h0
    · apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
      rw [hA' 0, hA' 1, hA' 2] at hF
      linear_combination hF

/-- **The prime 3, `n ≡ 3 (mod 4)`:** If `n ≡ 3 (mod 4)` and `n = 3^(2t+1) * n₀` with `n₀ ≡ 2 (mod 3)`,
then `ColsLe n (n - 3)`.  (Gives `ColsLe 51 48`, `ColsLe 123 120`, `ColsLe 195 192`, …) -/
theorem colsLe_three_mod_four_three {n t n₀ : ℕ} (h4 : n % 4 = 3)
    (hn : n = 3 ^ (2 * t + 1) * n₀) (hn0 : n₀ % 3 = 2) : ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have hn3 : 3 ≤ n := by omega
  have e1 : n - 3 + 1 = n - 2 := by omega
  rw [e1] at hD
  obtain ⟨A0, A1, A2, B0, B1, B2, W, hW, hA, hB, hAB⟩ := orth_pair_three h4 D hD
  have h3 := three_colN n
  have hnZ : (n : ℤ) = (3 : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) := by exact_mod_cast hn
  set S₀ : ℤ := (n₀ : ℤ) * ((n : ℤ) * (n : ℤ) - 1)
  have hS : colN n = (3 : ℤ) ^ (2 * t) * S₀ := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    simp only [S₀]; rw [h3, hnZ]; ring
  have hS0mod : S₀ % 3 = 1 := by
    have h3n : (3 : ℤ) ∣ (n : ℤ) := by rw [hnZ]; exact Dvd.intro ((3 : ℤ) ^ (2 * t) * (n₀ : ℤ)) (by ring)
    obtain ⟨q, hq⟩ := h3n
    have hn0Z : (n₀ : ℤ) % 3 = 2 := by exact_mod_cast hn0
    have : S₀ = 3 * ((n₀ : ℤ) * (3 * q * q)) - (n₀ : ℤ) := by simp only [S₀]; rw [hq]; ring
    rw [this]; omega
  -- Cross product identity (as in Theorem1/Equations.lean)
  let G : Fin 3 → ℤ := ![A1 * B2 - A2 * B1, A2 * B0 - A0 * B2, A0 * B1 - A1 * B0]
  let Av : Fin 3 → ℤ := ![W * A0, W * A1, W * A2]
  let Bv : Fin 3 → ℤ := ![W * B0, W * B1, W * B2]
  have hEraw : ∀ i : Fin 3, G i * G i + colN n * (Av i * Av i + (n : ℤ) * (Bv i * Bv i))
      = colN n * colN n * (n : ℤ) * (W * W * (W * W)) := by
    intro i; fin_cases i
    · dsimp [G, Av, Bv]
      linear_combination (B0 * B0 + B1 * B1 + B2 * B2 - B0 * B0) * hA
        + (colN n * (n : ℤ) * (W * W) - A0 * A0) * hB - (A1 * B1 + A2 * B2 - A0 * B0) * hAB
    · dsimp [G, Av, Bv]
      linear_combination (B0 * B0 + B1 * B1 + B2 * B2 - B1 * B1) * hA
        + (colN n * (n : ℤ) * (W * W) - A1 * A1) * hB - (A0 * B0 + A2 * B2 - A1 * B1) * hAB
    · dsimp [G, Av, Bv]
      linear_combination (B0 * B0 + B1 * B1 + B2 * B2 - B2 * B2) * hA
        + (colN n * (n : ℤ) * (W * W) - A2 * A2) * hB - (A0 * B0 + A1 * B1 - A2 * B2) * hAB
  -- Factor 3^t out of each G i
  have hGd : ∀ i, (3 : ℤ) ^ t ∣ G i := by
    intro i
    apply pow_dvd_of_pow_two_mul_dvd_sq Nat.prime_three t (G i)
    have h0 := hEraw i
    rw [hS, hnZ] at h0
    exact ⟨(3 : ℤ) ^ (2 * t) * S₀ * S₀ * ((3 : ℤ) ^ (2 * t + 1) * (n₀ : ℤ)) * (W * W * (W * W))
        - S₀ * (Av i * Av i + (3 : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) * (Bv i * Bv i)), by linear_combination h0⟩
  choose Gt hGt using hGd
  refine no_rep_three_mod_four_three (n₀ := (n₀ : ℤ)) (S₀ := S₀) (by omega) hS0mod _
    Av (fun i => (3 : ℤ) ^ t * Bv i) Gt ((3 : ℤ) ^ (2 * t) * (W * W)) rfl
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hW hW)) ?_ ?_
  · intro i
    apply mul_left_cancel₀ (pow_ne_zero (2 * t) (show (3 : ℤ) ≠ 0 by norm_num))
    have h0 := hEraw i
    rw [hS, hnZ, hGt i] at h0
    linear_combination h0
  · dsimp [Av]
    rw [hS, hnZ] at hA
    linear_combination (W * W) * hA

/-- **Prime `q ≡ 3 (mod 4)` dividing `n − 1` and dividing `S` to an odd power (`n ≡ 3 (mod 4)`):**
Generalizes the table's `n ≡ 19 (mod 24)` from `q = 3` to all primes `q ≡ 3 (mod 4)`.  The first
new cases are `n = 419, 507, 659`.  With this rule the bounds in Lean agree with the rational
(Hasse–Minkowski) bound at every run size up to 5000; without it they are one column above it at 54 of
them (`../programs/upper_bounds/rational_bound.py`, a computation). -/
theorem colsLe_three_mod_four_sub_prime {n q e : ℕ} {T : ℤ} (h4 : n % 4 = 3)
    (hq : q.Prime) (hq4 : q % 4 = 3) (hqn : q ∣ n - 1)
    (hS : colN n = (q : ℤ) ^ (2 * e + 1) * T) (hT : ¬ (q : ℤ) ∣ T) : ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 3 + 1 = n - 2 := by omega
  rw [e1] at hD
  obtain ⟨A0, A1, A2, B0, B1, B2, W, hW, hA, hB, hAB⟩ := orth_pair_three h4 D hD
  have hqnZ : (q : ℤ) ∣ (n : ℤ) - 1 := by
    have := Int.natCast_dvd_natCast.mpr hqn
    have h1 : 1 ≤ n := by omega
    rw [Int.natCast_sub h1] at this
    simpa using this
  rw [hS] at hA hB
  exact no_orth_pair hq hq4 hqnZ hT e A0 A1 A2 B0 B1 B2 W hW hA hB hAB

/-! ## Part 2: `n ≡ 1 (mod 4)`, `k = n − 3`, with `3^(2t) ∥ n` -/

/-- **`k = n − 3`:** If `n ≡ 1 (mod 4)`, `n ≥ 5`, and `n = 3^(2t) * n₀` with `t ≥ 1` and `n₀ ≡ 2 (mod 3)`,
then `ColsLe n (n - 4)`.  (In particular `ColsLe 153 149`, one column below the table, which gives
150 because the prime 17 divides 153 once; `Remarks.prime_divisor_bound` gives 149 there as well.) -/
theorem colsLe_one_mod_four_three_even {n t n₀ : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n)
    (ht : 1 ≤ t) (hn : n = 3 ^ (2 * t) * n₀) (hn0 : n₀ % 3 = 2) : ColsLe n (n - 4) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 4 + 1 = n - 3 := by omega
  rw [e1] at hD
  obtain ⟨X1, X2, Y, W, hW, hrep⟩ := rep_three_cols h4 hn5 D hD
  obtain ⟨e, rfl⟩ : ∃ e, t = e + 1 := ⟨t - 1, by omega⟩
  have h3 := three_colN n
  have hnZ : (n : ℤ) = (3 : ℤ) ^ (2 * (e + 1)) * (n₀ : ℤ) := by exact_mod_cast hn
  set T : ℤ := (n₀ : ℤ) * ((n : ℤ) * (n : ℤ) - 1)
  have hS : colN n = (3 : ℤ) ^ (2 * e + 1) * T := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    simp only [T]; rw [h3, hnZ]; ring
  have hT : ¬ (3 : ℤ) ∣ T := by
    have h3n : (3 : ℤ) ∣ (n : ℤ) := by
      rw [hnZ]; exact Dvd.intro ((3 : ℤ) ^ (2 * e + 1) * (n₀ : ℤ)) (by ring)
    obtain ⟨q, hq⟩ := h3n
    have hn0Z : (n₀ : ℤ) % 3 = 2 := by exact_mod_cast hn0
    have : T = 3 * ((n₀ : ℤ) * (3 * q * q)) - (n₀ : ℤ) := by simp only [T]; rw [hq]; ring
    intro ⟨k, hk⟩; omega
  have hrep' : Y * Y + (3 : ℤ) ^ (2 * e + 1) * T * (X1 * X1 + X2 * X2)
      = (n₀ : ℤ) * (((3 : ℤ) ^ (e + 1) * W) * ((3 : ℤ) ^ (e + 1) * W)) := by
    rw [hS, hnZ] at hrep; linear_combination hrep
  exact no_rep_prime Nat.prime_three (by norm_num) (show (3 : ℤ) ∣ (n₀ : ℤ) + 1 by omega) hT e
    X1 X2 Y ((3 : ℤ) ^ (e + 1) * W) (mul_ne_zero (pow_ne_zero _ (by norm_num)) hW) hrep'

/-! ## Part 3: 3-adic integral complement obstruction for `k = n − 2` -/

/-- **The 3-adic integral complement obstruction:**
Let `n ≥ 3` be odd with `n = 3^(2t) * n₀` (`t ≥ 1`, `3 ∤ n₀`).  Then `ColsLe n (n - 3)`.
Unlike the table, this uses **integrality** of the design matrix and rules out
`n = 9, 81, 99, …` where rational orthogonal matrices with `n − 2` columns do exist over `ℚ`. -/
theorem colsLe_three_adic_integral {n t n₀ : ℕ} (hodd : n % 2 = 1) (ht : 1 ≤ t)
    (hn : n = 3 ^ (2 * t) * n₀) (hn0 : ¬ 3 ∣ n₀) : ColsLe n (n - 3) := by
  have hn0pos : 1 ≤ n₀ := Nat.pos_of_ne_zero (fun h => hn0 (h ▸ dvd_zero 3))
  have h9 : 9 ≤ 3 ^ (2 * t) := by
    have : 2 ≤ 2 * t := by omega
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) this
  have hn9 : 9 ≤ n := by nlinarith
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 3 + 1 = n - 2 := by omega
  rw [e1] at hD
  set k : ℕ := n - 2
  have hk2 : k + 2 = n := by omega
  have hD' : IsOLH (k + 2) k D := by rwa [hk2]
  -- Extract the nonzero kernel vector w orthogonal to all k columns and to 1
  let x : ℕ → ℕ → ℤ := ent D
  have horth : ∀ l ∈ range k, ∀ l' ∈ range k,
      ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then colN n else 0 := by
    intro l hl l' hl'
    rw [← hk2]
    exact olh_orth hD' l hl l' hl'
  have hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0 := by
    intro l hl; exact olh_sum hD' l hl
  obtain ⟨w, ⟨i₀, hi₀, hwi₀⟩, hw0, hwx⟩ := exists_kernel k x
  have hWpos : 0 < wN k w := by
    unfold wN
    have hnn : ∀ i ∈ range (k + 2), (0 : ℤ) ≤ w i * w i := fun i _ => mul_self_nonneg (w i)
    have hle := Finset.single_le_sum hnn hi₀
    have hsq : 0 < w i₀ * w i₀ := mul_self_pos.mpr hwi₀
    omega
  have hWne : wN k w ≠ 0 := hWpos.ne'
  have hSne : colN n ≠ 0 := (colN_pos n (by omega)).ne'
  -- Exact 3-adic factorization of n and S = colN n
  have hnZ : (n : ℤ) = (3 : ℤ) ^ (2 * t) * (n₀ : ℤ) := by exact_mod_cast hn
  have h3 := three_colN n
  obtain ⟨e, rfl⟩ : ∃ e, t = e + 1 := ⟨t - 1, by omega⟩
  set S₀ : ℤ := (n₀ : ℤ) * ((n : ℤ) * (n : ℤ) - 1)
  have hSfac : colN n = (3 : ℤ) ^ (2 * e + 1) * S₀ := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    simp only [S₀]; rw [h3, hnZ]; ring
  have h3n₀ : ¬ (3 : ℤ) ∣ (n₀ : ℤ) := by exact_mod_cast hn0
  have h3S₀ : ¬ (3 : ℤ) ∣ S₀ := by
    have h3n : (3 : ℤ) ∣ (n : ℤ) := by
      rw [hnZ]; exact Dvd.intro ((3 : ℤ) ^ (2 * e + 1) * (n₀ : ℤ)) (by ring)
    obtain ⟨q, hq⟩ := h3n
    have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
    intro hdiv
    rcases hp3.dvd_or_dvd hdiv with h1 | h2
    · exact h3n₀ h1
    · obtain ⟨m, hm⟩ := h2
      have : (n : ℤ) * (n : ℤ) - 1 = 3 * (3 * q * q) - 1 := by rw [hq]; ring
      omega
  -- Step 1: From NN_det_sq, det² = S^k * n * W, so v_3(W) must be ODD!
  have hdet := NN_det_sq k x (colN n) w horth hsum hw0 hwx
  have hk2Z : ((k : ℤ) + 2) = (n : ℤ) := by exact_mod_cast hk2
  rw [hk2Z] at hdet
  have hdetne : (NN k x w).det ≠ 0 := by
    intro h0
    rw [h0] at hdet
    have hpos : 0 < colN n ^ k * (n : ℤ) * wN k w :=
      mul_pos (mul_pos (pow_pos (colN_pos n (by omega)) k) (by omega)) hWpos
    linarith
  obtain ⟨vD, D₀, hD₀, hDeq⟩ := exists_prime_pow_mul Nat.prime_three _ (NN k x w).det rfl hdetne
  obtain ⟨vW, W₀, hW₀, hWeq⟩ := exists_prime_pow_mul Nat.prime_three _ (wN k w) rfl hWne
  simp only [Nat.cast_ofNat] at hD₀ hDeq hW₀ hWeq
  have hvW_odd : vW % 2 = 1 := by
    have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
    have hLHS : (NN k x w).det ^ 2 = (3 : ℤ) ^ (2 * vD) * (D₀ * D₀) := by rw [hDeq]; ring
    have hRHS : colN n ^ k * (n : ℤ) * wN k w
        = (3 : ℤ) ^ (k * (2 * e + 1) + 2 * (e + 1) + vW) * (S₀ ^ k * (n₀ : ℤ) * W₀) := by
      rw [hSfac, hnZ, hWeq, mul_pow, ← pow_mul]
      ring
    have hndL : ¬ (3 : ℤ) ∣ D₀ * D₀ := fun hd => (hp3.dvd_or_dvd hd).elim hD₀ hD₀
    have hndR : ¬ (3 : ℤ) ∣ S₀ ^ k * (n₀ : ℤ) * W₀ := by
      intro hd
      rcases hp3.dvd_or_dvd hd with h1 | h2
      · rcases hp3.dvd_or_dvd h1 with h3 | h4
        · exact h3S₀ (hp3.dvd_of_dvd_pow h3)
        · exact h3n₀ h4
      · exact hW₀ h2
    have hval := prime_pow_eq_of_mul Nat.prime_three
      (a := 2 * vD) (b := k * (2 * e + 1) + 2 * (e + 1) + vW) hndL hndR
      (by simpa only [Nat.cast_ofNat] using hLHS.symm.trans (hdet.trans hRHS))
    -- k = n - 2 is odd, 2*e + 1 is odd, so k*(2*e + 1) is odd!
    have hkodd : k % 2 = 1 := by omega
    have hmulodd : (k * (2 * e + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hkodd]; norm_num
    omega
  -- Step 2: Row identity at row 0:
  -- S * W + S * n * w(0)² = n * W * (S - R₀).
  -- v_3(S * W) = (2e + 1) + vW is EVEN, whereas v_3(RHS) ≥ 2(e + 1) + vW = v_3(S * W) + 1!
  -- Thus v_3(S * n * w(0)²) must equal v_3(S * W) (EVEN), contradicting v_3(S * n * w(0)²) = 4e + 3 + 2 v_3(w(0)) (ODD)!
  have hrow := row_identity k x (colN n) w horth hsum hw0 hwx hSne hWne 0 (by omega)
  rw [hk2Z] at hrow
  set R₀ : ℤ := ∑ l ∈ range k, x 0 l * x 0 l
  have hId : colN n * wN k w + colN n * (n : ℤ) * (w 0 * w 0) = (n : ℤ) * wN k w * (colN n - R₀) := by
    linear_combination hrow
  have hRHSdiv : (3 : ℤ) ^ (2 * e + 1 + vW + 1) ∣ (n : ℤ) * wN k w * (colN n - R₀) := by
    rw [hnZ, hWeq]
    refine ⟨(n₀ : ℤ) * W₀ * (colN n - R₀), ?_⟩
    have e2 : 2 * e + 1 + vW + 1 = 2 * (e + 1) + vW := by omega
    rw [e2, pow_add]; ring
  have hSW_ndiv : ¬ (3 : ℤ) ^ (2 * e + 1 + vW + 1) ∣ colN n * wN k w := by
    intro hd
    rw [hSfac, hWeq] at hd
    have e3 : (3 : ℤ) ^ (2 * e + 1) * S₀ * ((3 : ℤ) ^ vW * W₀)
        = (3 : ℤ) ^ (2 * e + 1 + vW) * (S₀ * W₀) := by rw [pow_add]; ring
    rw [e3, pow_succ] at hd
    have h3SW := (mul_dvd_mul_iff_left (pow_ne_zero _ (show (3 : ℤ) ≠ 0 by norm_num))).mp hd
    have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
    exact (hp3.dvd_or_dvd h3SW).elim h3S₀ hW₀
  have hw0ne : w 0 ≠ 0 := by
    intro h0
    rw [h0] at hId
    have h1 : colN n * wN k w = (n : ℤ) * wN k w * (colN n - R₀) := by linarith
    rw [← h1] at hRHSdiv
    exact hSW_ndiv hRHSdiv
  obtain ⟨vb, u₀, hu₀, hw0eq⟩ := exists_prime_pow_mul Nat.prime_three _ (w 0) rfl hw0ne
  simp only [Nat.cast_ofNat] at hu₀ hw0eq
  have hT2fac : colN n * (n : ℤ) * (w 0 * w 0)
      = (3 : ℤ) ^ (4 * e + 3 + 2 * vb) * (S₀ * (n₀ : ℤ) * (u₀ * u₀)) := by
    rw [hSfac, hnZ, hw0eq]
    have e4 : 4 * e + 3 + 2 * vb = (2 * e + 1) + 2 * (e + 1) + vb + vb := by omega
    rw [e4, pow_add, pow_add, pow_add]; ring
  have hT2nd : ¬ (3 : ℤ) ∣ S₀ * (n₀ : ℤ) * (u₀ * u₀) := by
    have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
    intro hd
    rcases hp3.dvd_or_dvd hd with h1 | h2
    · exact (hp3.dvd_or_dvd h1).elim h3S₀ h3n₀
    · exact (hp3.dvd_or_dvd h2).elim hu₀ hu₀
  -- Compare 2e + 1 + vW (EVEN) vs 4e + 3 + 2*vb (ODD)
  rcases Nat.lt_or_gt_of_ne (show 2 * e + 1 + vW ≠ 4 * e + 3 + 2 * vb by omega) with hlt | hgt
  · -- 2e + 1 + vW + 1 ≤ 4e + 3 + 2*vb, so 3^(2e+1+vW+1) divides Term 2 AND RHS, hence divides Term 1!
    have hT2div : (3 : ℤ) ^ (2 * e + 1 + vW + 1) ∣ colN n * (n : ℤ) * (w 0 * w 0) := by
      rw [hT2fac]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have hT1eq : colN n * wN k w = (n : ℤ) * wN k w * (colN n - R₀) - colN n * (n : ℤ) * (w 0 * w 0) := by
      linarith
    exact hSW_ndiv (by rw [hT1eq]; exact dvd_sub hRHSdiv hT2div)
  · -- 4e + 3 + 2*vb + 1 ≤ 2e + 1 + vW, so 3^(4e+3+2*vb+1) divides Term 1 AND RHS, hence divides Term 2!
    have hT1div : (3 : ℤ) ^ (4 * e + 3 + 2 * vb + 1) ∣ colN n * wN k w := by
      rw [hSfac, hWeq]
      have e3 : (3 : ℤ) ^ (2 * e + 1) * S₀ * ((3 : ℤ) ^ vW * W₀)
          = (3 : ℤ) ^ (2 * e + 1 + vW) * (S₀ * W₀) := by rw [pow_add]; ring
      rw [e3]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have hRdiv : (3 : ℤ) ^ (4 * e + 3 + 2 * vb + 1) ∣ (n : ℤ) * wN k w * (colN n - R₀) :=
      dvd_trans (pow_dvd_pow _ (by omega)) hRHSdiv
    have hT2eq : colN n * (n : ℤ) * (w 0 * w 0) = (n : ℤ) * wN k w * (colN n - R₀) - colN n * wN k w := by
      linarith
    have hT2div : (3 : ℤ) ^ (4 * e + 3 + 2 * vb + 1) ∣ colN n * (n : ℤ) * (w 0 * w 0) := by
      rw [hT2eq]; exact dvd_sub hRdiv hT1div
    rw [hT2fac, pow_succ] at hT2div
    exact hT2nd ((mul_dvd_mul_iff_left (pow_ne_zero _ (show (3 : ℤ) ≠ 0 by norm_num))).mp hT2div)

/-! ## Part 4: single run sizes -/

private theorem nsq_neg3_mod5 (a b : ℤ) (h : (5 : ℤ) ∣ 3 * (a * a) + b * b) :
    (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b := by
  set ra := a % 5
  set rb := b % 5
  have hra : ra = 0 ∨ ra = 1 ∨ ra = 2 ∨ ra = 3 ∨ ra = 4 := by omega
  have hrb : rb = 0 ∨ rb = 1 ∨ rb = 2 ∨ rb = 3 ∨ rb = 4 := by omega
  obtain ⟨k, hk⟩ := h
  have ha : a = 5 * (a / 5) + ra := by omega
  have hb : b = 5 * (b / 5) + rb := by omega
  have hm : 3 * (ra * ra) + rb * rb
      = 5 * (k - 3 * (5 * (a / 5) ^ 2 + 2 * (a / 5) * ra) - (5 * (b / 5) ^ 2 + 2 * (b / 5) * rb)) := by
    linear_combination hk - 3 * (a + 5 * (a / 5) + ra) * ha - (b + 5 * (b / 5) + rb) * hb
  rcases hra with hra | hra | hra | hra | hra <;> rcases hrb with hrb | hrb | hrb | hrb | hrb
  all_goals (rw [hra, hrb] at hm; omega)

private theorem nsq_pos3_mod5 (a b : ℤ) (h : (5 : ℤ) ∣ 3 * (a * a) - b * b) :
    (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b := by
  set ra := a % 5
  set rb := b % 5
  have hra : ra = 0 ∨ ra = 1 ∨ ra = 2 ∨ ra = 3 ∨ ra = 4 := by omega
  have hrb : rb = 0 ∨ rb = 1 ∨ rb = 2 ∨ rb = 3 ∨ rb = 4 := by omega
  obtain ⟨k, hk⟩ := h
  have ha : a = 5 * (a / 5) + ra := by omega
  have hb : b = 5 * (b / 5) + rb := by omega
  have hm : 3 * (ra * ra) - rb * rb
      = 5 * (k - 3 * (5 * (a / 5) ^ 2 + 2 * (a / 5) * ra) + (5 * (b / 5) ^ 2 + 2 * (b / 5) * rb)) := by
    linear_combination hk - 3 * (a + 5 * (a / 5) + ra) * ha + (b + 5 * (b / 5) + rb) * hb
  rcases hra with hra | hra | hra | hra | hra <;> rcases hrb with hrb | hrb | hrb | hrb | hrb
  all_goals (rw [hra, hrb] at hm; omega)

/-- `k*(9) ≤ 6` (by the 3-adic integral complement obstruction; the table gives 7). -/
theorem bound_9 : ColsLe 9 6 :=
  colsLe_three_adic_integral (n := 9) (t := 1) (n₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(33) ≤ 30`, with the prime 3.  (The table gives the same bound with the prime 11: `theorem2_upper`.) -/
theorem bound_33 : ColsLe 33 30 :=
  colsLe_one_mod_four_three (n := 33) (t := 0) (n₀ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(35) ≤ 32`, an instance of the table, with the prime 5. -/
theorem bound_35 : ColsLe 35 32 :=
  colsLe_three_mod_four_prime (n := 35) (p := 5) (t := 0) (n₀ := 7) (by norm_num)
    (by decide) (by norm_num) nsq_pos3_mod5 (by norm_num) (by norm_num)

/-- `k*(51) ≤ 48`, with the prime 3.  (The table gives the same bound with the prime 17.) -/
theorem bound_51 : ColsLe 51 48 :=
  colsLe_three_mod_four_three (n := 51) (t := 0) (n₀ := 17) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(81) ≤ 78` (3-adic integral complement obstruction; the table gives 79). -/
theorem bound_81 : ColsLe 81 78 :=
  colsLe_three_adic_integral (n := 81) (t := 2) (n₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(99) ≤ 96` (3-adic integral complement obstruction; the table gives 97). -/
theorem bound_99 : ColsLe 99 96 :=
  colsLe_three_adic_integral (n := 99) (t := 1) (n₀ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(105) ≤ 102`, with the prime 3.  (The table gives the same bound with the prime 5.) -/
theorem bound_105 : ColsLe 105 102 :=
  colsLe_one_mod_four_three (n := 105) (t := 0) (n₀ := 35) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(123) ≤ 120`, with the prime 3.  (The table gives the same bound with the prime 41.) -/
theorem bound_123 : ColsLe 123 120 :=
  colsLe_three_mod_four_three (n := 123) (t := 0) (n₀ := 41) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(145) ≤ 142`, an instance of the table, with the prime 5. -/
theorem bound_145 : ColsLe 145 142 :=
  colsLe_one_mod_four_prime (n := 145) (p := 5) (t := 0) (n₀ := 29) (by norm_num) (by norm_num)
    (by decide) (by norm_num) nsq_neg3_mod5 (by norm_num) (by norm_num)

/-- **`k*(153) ≤ 149`**.  (The table gives 150, with the prime 17.) -/
theorem bound_153 : ColsLe 153 149 :=
  colsLe_one_mod_four_three_even (n := 153) (t := 1) (n₀ := 17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `k*(155) ≤ 152`, an instance of the table, with the prime 5. -/
theorem bound_155 : ColsLe 155 152 :=
  colsLe_three_mod_four_prime (n := 155) (p := 5) (t := 0) (n₀ := 31) (by norm_num)
    (by decide) (by norm_num) nsq_pos3_mod5 (by norm_num) (by norm_num)

/-- `k*(171) ≤ 168`, by the 3-adic integral complement obstruction.  (The table gives the same bound with the prime 19.) -/
theorem bound_171 : ColsLe 171 168 :=
  colsLe_three_adic_integral (n := 171) (t := 1) (n₀ := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(177) ≤ 174`, with the prime 3.  (The table gives the same bound with the prime 59.) -/
theorem bound_177 : ColsLe 177 174 :=
  colsLe_one_mod_four_three (n := 177) (t := 0) (n₀ := 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(195) ≤ 192`, with the prime 3.  (The table gives the same bound with the prime 5.) -/
theorem bound_195 : ColsLe 195 192 :=
  colsLe_three_mod_four_three (n := 195) (t := 0) (n₀ := 65) (by norm_num) (by norm_num) (by norm_num)

/-- **`k*(369) ≤ 365`**, the first run size where `colsLe_one_mod_four_three_even` is below both
the table and `prime_divisor_bound`, by one column: the table gives 366 because the
prime 41 divides 369 once, and `prime_divisor_bound` does not apply because
`369 + 1 = 2 · 5 · 37` has no prime `≡ 3 (mod 4)`. -/
theorem bound_369 : ColsLe 369 365 :=
  colsLe_one_mod_four_three_even (n := 369) (t := 1) (n₀ := 41) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `k*(419) ≤ 416` (first new case of `colsLe_three_mod_four_sub_prime`, via `q = 11 ∣ 418`). -/
theorem bound_419 : ColsLe 419 416 := by
  have h3 := three_colN 419
  have hS : colN 419 = (11 : ℤ) ^ (2 * 0 + 1) * 2229080 := by norm_num at h3 ⊢; omega
  exact colsLe_three_mod_four_sub_prime (n := 419) (q := 11) (e := 0) (T := 2229080)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by exact_mod_cast hS) (by norm_num)

/-- `k*(507) ≤ 504` (via `q = 11 ∣ 506`). -/
theorem bound_507 : ColsLe 507 504 := by
  have h3 := three_colN 507
  have hS : colN 507 = (11 : ℤ) ^ (2 * 0 + 1) * 3949192 := by norm_num at h3 ⊢; omega
  exact colsLe_three_mod_four_sub_prime (n := 507) (q := 11) (e := 0) (T := 3949192)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by exact_mod_cast hS) (by norm_num)

/-- `k*(659) ≤ 656` (via `q = 7 ∣ 658`). -/
theorem bound_659 : ColsLe 659 656 := by
  have h3 := three_colN 659
  have hS : colN 659 = (7 : ℤ) ^ (2 * 0 + 1) * 13628120 := by norm_num at h3 ⊢; omega
  exact colsLe_three_mod_four_sub_prime (n := 659) (q := 7) (e := 0) (T := 13628120)
    (by norm_num) (by decide) (by norm_num) (by norm_num) (by exact_mod_cast hS) (by norm_num)

end OLH
