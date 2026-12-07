import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Theorem1.NineteenMod24

/-!
# Theorem 1 (b): a prime that divides `n` to an odd power

Let `n` be odd and let a prime `p` divide `n` to an odd power.  If `n ≡ 1 (mod 4)` and `p ≡ 2 (mod 3)`, or
`n ≡ 3 (mod 4)` and `p ≡ 5` or `7 (mod 12)`, then no design has `n` runs and `n − 2` columns
(`colsLe_prime_divides`, the last case of Theorem 1 (b)).

The proof reads the equations of the other cases modulo `p`:

* `n ≡ 1 (mod 4)`: `Y² + S X² = n W²` (`rep_two_cols` in `Theorem1/FiveModEight.lean`).  With
  `n = p^(2t+1) n₀` and `S = p^(2t+1) S₀` it says `Y² = p^(2t+1) (n₀ W² − S₀ X²)`, and `p` divides
  `n₀ W² − S₀ X²` to an even power, because `−3` is not a square modulo `p` (`colsLe_one_mod_four_prime`);
* `n ≡ 3 (mod 4)`: `G_i² + S (A_i² + n B_i²) = S² n W²` and `A₁² + A₂² + A₃² = S n W²`
  (`orth_pair_three` in `Theorem1/NineteenMod24.lean`), by descent, because `3` is not a square modulo
  `p` (`colsLe_three_mod_four_prime`).

That `−3` and `3` are not squares modulo these primes is the law of quadratic reciprocity, from Mathlib
(`legendreSym_neg_three`, `legendreSym_three`).
-/

open Finset

namespace OLH

open OLHDist OLHCancel

/-! ## Powers of a prime -/

/-- Every nonzero integer `z` factors as `p^v * z₀` with `¬ (p ∣ z₀)`. -/
theorem exists_prime_pow_mul {p : ℕ} (hp : p.Prime) :
    ∀ (m : ℕ) (z : ℤ), z.natAbs = m → z ≠ 0 → ∃ v : ℕ, ∃ z₀ : ℤ, ¬ (p : ℤ) ∣ z₀ ∧ z = (p : ℤ) ^ v * z₀ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro z hm hz
    by_cases hd : (p : ℤ) ∣ z
    · obtain ⟨z', rfl⟩ := hd
      have hz' : z' ≠ 0 := by rintro rfl; exact hz (by simp)
      have hlt : z'.natAbs < m := by
        rw [← hm, Int.natAbs_mul, Int.natAbs_natCast]
        have h2 := hp.two_le
        have hpos := Int.natAbs_pos.mpr hz'
        nlinarith
      obtain ⟨v, z₀, hnd, heq⟩ := ih _ hlt z' rfl hz'
      refine ⟨v + 1, z₀, hnd, ?_⟩
      rw [heq]; ring
    · exact ⟨0, z, hd, by simp⟩

/-- If `p` is prime and `p^(2*k) ∣ z * z`, then `p^k ∣ z`. -/
theorem pow_dvd_of_pow_two_mul_dvd_sq {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) (z : ℤ), (p : ℤ) ^ (2 * k) ∣ z * z → (p : ℤ) ^ k ∣ z := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  intro k
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z h
    have h1 : (p : ℤ) ∣ z * z := by
      simpa using dvd_trans (pow_dvd_pow (p : ℤ) (show 1 ≤ 2 * (k + 1) by omega)) h
    obtain ⟨z', rfl⟩ := (hprime.dvd_or_dvd h1).elim id id
    have h2 : (p : ℤ) ^ (2 * k) ∣ z' * z' := by
      have e1 : (p : ℤ) ^ (2 * (k + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * k) := by ring
      have e2 : (p : ℤ) * z' * ((p : ℤ) * z') = (p : ℤ) ^ 2 * (z' * z') := by ring
      rw [e1, e2] at h
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).mp h
    obtain ⟨w, hw⟩ := ih z' h2
    exact ⟨w, by rw [hw]; ring⟩

/-! ## `n ≡ 1 (mod 4)` -/

/-- General descent for `Y² + p^(2t+1) S₀ X² = p^(2t+1) n₀ W²` when `3 S₀ ≡ -n₀ (mod p)` and
`3 a² + b² ≡ 0 (mod p) → p ∣ a ∧ p ∣ b` (which holds for every prime `p ≡ 2 (mod 3)`, `p ≥ 5`). -/
private theorem no_rep_two_prime_aux {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnsq : ∀ a b : ℤ, (p : ℤ) ∣ 3 * (a * a) + b * b → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)
    {n₀ S₀ : ℤ} (hn₀ : ¬ (p : ℤ) ∣ n₀) (hrel : (p : ℤ) ∣ 3 * S₀ + n₀) (t : ℕ) :
    ∀ (X Y W : ℤ), W ≠ 0 →
      Y * Y + (p : ℤ) ^ (2 * t + 1) * S₀ * (X * X) = (p : ℤ) ^ (2 * t + 1) * n₀ * (W * W) → False := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hp3 : ¬ (p : ℤ) ∣ 3 := by
    intro h; have := Int.le_of_dvd (by norm_num) h; omega
  -- Helper: p-adic valuation of (n₀ W² - S₀ X²) is ALWAYS even when (W, X) ≠ (0, 0)!
  have heven : ∀ (s : ℕ) (W X : ℤ), W.natAbs + X.natAbs = s → (W ≠ 0 ∨ X ≠ 0) →
      ∃ m : ℕ, (p : ℤ) ^ (2 * m) ∣ n₀ * (W * W) - S₀ * (X * X) ∧
        ¬ (p : ℤ) ^ (2 * m + 1) ∣ n₀ * (W * W) - S₀ * (X * X) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro W X hs hne
      by_cases hd : (p : ℤ) ∣ n₀ * (W * W) - S₀ * (X * X)
      · have h3d : (p : ℤ) ∣ n₀ * (3 * (W * W) + X * X) := by
          obtain ⟨u, hu⟩ := hd
          obtain ⟨v, hv⟩ := hrel
          exact ⟨3 * u + v * (X * X), by linear_combination 3 * hu + (X * X) * hv⟩
        have hsq := (hprime.dvd_or_dvd h3d).resolve_left hn₀
        obtain ⟨⟨W', rfl⟩, ⟨X', rfl⟩⟩ := hnsq W X hsq
        have hne' : W' ≠ 0 ∨ X' ≠ 0 := by
          rcases hne with h | h
          · left; rintro rfl; exact h (by simp)
          · right; rintro rfl; exact h (by simp)
        have hlt : W'.natAbs + X'.natAbs < s := by
          rw [← hs, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          have h2 := hp.two_le
          have hW := Nat.mul_le_mul_right W'.natAbs h2
          have hX := Nat.mul_le_mul_right X'.natAbs h2
          rcases hne' with h | h <;> have := Int.natAbs_pos.mpr h <;> omega
        obtain ⟨m, hm1, hm2⟩ := ih _ hlt W' X' rfl hne'
        have e : n₀ * ((p : ℤ) * W' * ((p : ℤ) * W')) - S₀ * ((p : ℤ) * X' * ((p : ℤ) * X'))
            = (p : ℤ) ^ 2 * (n₀ * (W' * W') - S₀ * (X' * X')) := by ring
        refine ⟨m + 1, ?_, ?_⟩
        · rw [e, show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]; exact mul_dvd_mul_left _ hm1
        · intro hdiv
          rw [e, show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by ring, pow_add] at hdiv
          exact hm2 ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).mp hdiv)
      · exact ⟨0, by simp, by simpa using hd⟩
  intro X Y W hW h
  have hY : Y * Y = (p : ℤ) ^ (2 * t + 1) * (n₀ * (W * W) - S₀ * (X * X)) := by linear_combination h
  obtain ⟨m, hm1, hm2⟩ := heven _ W X rfl (Or.inl hW)
  by_cases hY0 : Y = 0
  · rw [hY0] at hY
    have h0 : n₀ * (W * W) - S₀ * (X * X) = 0 := by
      have h1 : (p : ℤ) ^ (2 * t + 1) * (n₀ * (W * W) - S₀ * (X * X)) = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hp0)
    rw [h0] at hm2
    exact hm2 (dvd_zero _)
  · obtain ⟨vY, Y₀, hY₀, hYeq⟩ := exists_prime_pow_mul hp _ Y rfl hY0
    have hYsq : Y * Y = (p : ℤ) ^ (2 * vY) * (Y₀ * Y₀) := by rw [hYeq]; ring
    have hYnd : ¬ (p : ℤ) ∣ Y₀ * Y₀ := fun hd => (hprime.dvd_or_dvd hd).elim hY₀ hY₀
    -- RHS has exact p-valuation 2*t + 1 + 2*m (odd), LHS has exact p-valuation 2*vY (even)!
    have hR1 : (p : ℤ) ^ (2 * t + 1 + 2 * m) ∣ Y * Y := by
      rw [hY, pow_add]; exact mul_dvd_mul_left _ hm1
    have hR2 : ¬ (p : ℤ) ^ (2 * t + 1 + (2 * m + 1)) ∣ Y * Y := by
      intro hd; rw [hY, pow_add] at hd
      exact hm2 ((mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp hd)
    rcases Nat.lt_or_ge (2 * vY) (2 * t + 1 + 2 * m) with hlt | hge
    · rw [hYsq] at hR1
      have hd : (p : ℤ) ^ (2 * vY + 1) ∣ (p : ℤ) ^ (2 * vY) * (Y₀ * Y₀) :=
        dvd_trans (pow_dvd_pow _ (by omega)) hR1
      rw [pow_succ] at hd
      exact hYnd ((mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp hd)
    · have hgt : 2 * t + 1 + (2 * m + 1) ≤ 2 * vY := by omega
      apply hR2
      rw [hYsq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hgt) _

/-- **The case `n ≡ 1 (mod 4)`.**  If a prime `p ≥ 5` divides `n` to an odd power, `n = p^(2t+1) n₀` with
`p ∤ n₀`, and `−3` is not a square modulo `p` (stated as: `p ∣ 3a² + b²` only if `p ∣ a` and `p ∣ b`), then
`k*(n) ≤ n − 3`. -/
theorem colsLe_one_mod_four_prime {n p t n₀ : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n)
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnsq : ∀ a b : ℤ, (p : ℤ) ∣ 3 * (a * a) + b * b → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)
    (hn : n = p ^ (2 * t + 1) * n₀) (hn0 : ¬ p ∣ n₀) : ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 3 + 1 = n - 2 := by omega
  rw [e1] at hD
  obtain ⟨X, Y, W, hW, hrep⟩ := rep_two_cols h4 hn5 D hD
  have h3 := three_colN n
  have hnZ : (n : ℤ) = (p : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) := by exact_mod_cast hn
  have h3p : ¬ (p : ℤ) ∣ 3 := by intro h; have := Int.le_of_dvd (by norm_num) h; omega
  have hp_dvd_S : (p : ℤ) ^ (2 * t + 1) ∣ colN n := by
    have h1 : (p : ℤ) ^ (2 * t + 1) ∣ 3 * colN n := by
      rw [h3, hnZ]; exact Dvd.intro ((n₀ : ℤ) * (((p : ℤ) ^ (2 * t + 1) * (n₀ : ℤ)) ^ 2 - 1)) (by ring)
    have hcop : IsCoprime ((p : ℤ) ^ (2 * t + 1)) 3 := by
      apply IsCoprime.pow_left
      exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h3p
    exact hcop.dvd_of_dvd_mul_left h1
  obtain ⟨S₀, hS₀⟩ := hp_dvd_S
  have hrel : (p : ℤ) ∣ 3 * S₀ + (n₀ : ℤ) := by
    have hmul : (p : ℤ) ^ (2 * t + 1) * (3 * S₀) = (p : ℤ) ^ (2 * t + 1) * ((n₀ : ℤ) * ((n : ℤ) * (n : ℤ) - 1)) := by
      linear_combination -(3 * hS₀) + h3 + ((n : ℤ) * (n : ℤ) - 1) * hnZ
    have h3S0 : 3 * S₀ = (n₀ : ℤ) * ((n : ℤ) * (n : ℤ) - 1) :=
      mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hmul
    have hpn : (p : ℤ) ∣ (n : ℤ) := by rw [hnZ]; exact Dvd.intro ((p : ℤ) ^ (2 * t) * (n₀ : ℤ)) (by ring)
    obtain ⟨q, hq⟩ := hpn
    exact ⟨(n₀ : ℤ) * (p : ℤ) * q * q, by rw [h3S0, hq]; ring⟩
  have hn0Z : ¬ (p : ℤ) ∣ (n₀ : ℤ) := by exact_mod_cast hn0
  rw [hS₀, hnZ] at hrep
  exact no_rep_two_prime_aux hp hp5 hnsq hn0Z hrel t X Y W hW hrep

/-! ## `n ≡ 3 (mod 4)` -/

/-- Descent for `n ≡ 3 (mod 4)` and prime `p ≥ 5` with `3` non-square mod `p` (`p ≡ 5` or `7 (mod 12)`):
`G_i² + p S₀ (A_i² + p n₀ B_i²) = p³ n₀ S₀² W²` and `A₀² + A₁² + A₂² = p² n₀ S₀ W²` (where `3 S₀ ≡ -n₀ (mod p)`)
have no solution with `W ≠ 0`. -/
private theorem no_rep_three_mod_four_prime_aux {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnsq3 : ∀ a b : ℤ, (p : ℤ) ∣ 3 * (a * a) - b * b → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)
    {n₀ S₀ : ℤ} (hn₀ : ¬ (p : ℤ) ∣ n₀) (hrel : (p : ℤ) ∣ 3 * S₀ + n₀) :
    ∀ (m : ℕ) (A B G : Fin 3 → ℤ) (W : ℤ), W.natAbs = m → W ≠ 0 →
      (∀ i, G i * G i + (p : ℤ) * S₀ * (A i * A i + (p : ℤ) * n₀ * (B i * B i))
        = (p : ℤ) * (p : ℤ) * (p : ℤ) * n₀ * S₀ * S₀ * (W * W)) →
      A 0 * A 0 + A 1 * A 1 + A 2 * A 2 = (p : ℤ) * (p : ℤ) * n₀ * S₀ * (W * W) → False := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hp2 : ¬ (p : ℤ) ∣ 2 := by intro h; have := Int.le_of_dvd (by norm_num) h; omega
  have hp3 : ¬ (p : ℤ) ∣ 3 := by intro h; have := Int.le_of_dvd (by norm_num) h; omega
  have hS0nd : ¬ (p : ℤ) ∣ S₀ := by
    intro h
    obtain ⟨u, hu⟩ := hrel
    obtain ⟨v, hv⟩ := h
    exact hn₀ ⟨u - 3 * v, by linear_combination hu - 3 * hv⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A B G W hm hW hE hF
    -- Step 1: p | G i for all i
    have hGd : ∀ i, (p : ℤ) ∣ G i := by
      intro i
      have h1 : (p : ℤ) ∣ G i * G i :=
        ⟨(p : ℤ) * (p : ℤ) * n₀ * S₀ * S₀ * (W * W) - S₀ * (A i * A i + (p : ℤ) * n₀ * (B i * B i)),
          by linear_combination hE i⟩
      exact (hprime.dvd_or_dvd h1).elim id id
    choose g hg using hGd
    -- Step 2: p | A i for all i
    have hAd : ∀ i, (p : ℤ) ∣ A i := by
      intro i
      have h0 := hE i; rw [hg i] at h0
      have h1 : S₀ * (A i * A i) = (p : ℤ) * ((p : ℤ) * n₀ * S₀ * S₀ * (W * W) - g i * g i - S₀ * n₀ * (B i * B i)) := by
        apply mul_left_cancel₀ hp0; linear_combination h0
      have h2 := (hprime.dvd_or_dvd ⟨_, h1⟩).resolve_left hS0nd
      exact (hprime.dvd_or_dvd h2).elim id id
    choose a ha using hAd
    -- Reduced equations after dividing by p²:
    -- (E1): g_i² + n₀ S₀ B_i² + p S₀ a_i² = p n₀ S₀² W²
    have hE1 : ∀ i, g i * g i + n₀ * S₀ * (B i * B i) + (p : ℤ) * S₀ * (a i * a i)
        = (p : ℤ) * n₀ * S₀ * S₀ * (W * W) := by
      intro i
      apply mul_left_cancel₀ (mul_ne_zero hp0 hp0)
      have h0 := hE i; rw [hg i, ha i] at h0; linear_combination h0
    -- (F1): a0² + a1² + a2² = n₀ S₀ W²
    have hF1 : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = n₀ * S₀ * (W * W) := by
      apply mul_left_cancel₀ (mul_ne_zero hp0 hp0)
      rw [ha 0, ha 1, ha 2] at hF; linear_combination hF
    -- Step 3: Mod p in (E1) gives 3 g_i² - (n₀ B_i)² ≡ 0 (mod p), so p | g_i and p | B_i!
    have hgB : ∀ i, (p : ℤ) ∣ g i ∧ (p : ℤ) ∣ B i := by
      intro i
      have h3g : (p : ℤ) ∣ 3 * (g i * g i) - (n₀ * B i) * (n₀ * B i) := by
        obtain ⟨v, hv⟩ := hrel
        exact ⟨3 * (n₀ * S₀ * S₀ * (W * W) - S₀ * (a i * a i)) - n₀ * (B i * B i) * v,
          by linear_combination 3 * hE1 i - n₀ * (B i * B i) * hv⟩
      obtain ⟨hgi, hnB⟩ := hnsq3 (g i) (n₀ * B i) h3g
      exact ⟨hgi, (hprime.dvd_or_dvd hnB).resolve_left hn₀⟩
    choose g' hg' using fun i => (hgB i).1
    choose B' hB' using fun i => (hgB i).2
    -- Step 4: Divide (E1) by p: p(g'_i² + n₀ S₀ B'_i²) + S₀ a_i² = n₀ S₀² W², so a_i² ≡ n₀ S₀ W² (mod p)!
    have ha_mod : ∀ i, (p : ℤ) ∣ a i * a i - n₀ * S₀ * (W * W) := by
      intro i
      have h0 := hE1 i; rw [hg' i, hB' i] at h0
      have h1 : S₀ * (a i * a i - n₀ * S₀ * (W * W))
          = (p : ℤ) * (-(g' i * g' i + n₀ * S₀ * (B' i * B' i))) := by
        apply mul_left_cancel₀ hp0; linear_combination h0
      exact (hprime.dvd_or_dvd ⟨_, h1⟩).resolve_left hS0nd
    -- Step 5: Summing ha_mod over i = 0,1,2 and comparing with hF1 gives p | 2 n₀ S₀ W² -> p | W!
    have hWd : (p : ℤ) ∣ W := by
      obtain ⟨u0, hu0⟩ := ha_mod 0
      obtain ⟨u1, hu1⟩ := ha_mod 1
      obtain ⟨u2, hu2⟩ := ha_mod 2
      have h2W : (p : ℤ) ∣ 2 * n₀ * S₀ * (W * W) :=
        ⟨-(u0 + u1 + u2), by linear_combination hF1 - hu0 - hu1 - hu2⟩
      have h1 := (hprime.dvd_or_dvd h2W).resolve_left
        (fun h => (hprime.dvd_or_dvd h).elim (fun h' => (hprime.dvd_or_dvd h').elim hp2 hn₀) hS0nd)
      exact (hprime.dvd_or_dvd h1).elim id id
    obtain ⟨W', rfl⟩ := hWd
    -- Step 6: Since p | W and p | a_i² - n₀ S₀ W², p | a_i for all i!
    have ha'd : ∀ i, (p : ℤ) ∣ a i := by
      intro i
      obtain ⟨u, hu⟩ := ha_mod i
      have h1 : (p : ℤ) ∣ a i * a i := ⟨u + (p : ℤ) * n₀ * S₀ * (W' * W'), by linear_combination hu⟩
      exact (hprime.dvd_or_dvd h1).elim id id
    choose a' ha' using ha'd
    -- The numbers `G_i/p = p g'_i`, `A_i/p = p a'_i`, `B_i/p = B'_i` and `W/p = W'` satisfy the same two equations.
    have hW' : W' ≠ 0 := by rintro rfl; exact hW (by simp)
    have hlt : W'.natAbs < m := by
      rw [← hm, Int.natAbs_mul, Int.natAbs_natCast]
      have h2 := hp.two_le; have hpos := Int.natAbs_pos.mpr hW'; nlinarith
    refine ih _ hlt (fun i => (p : ℤ) * a' i) B' (fun i => (p : ℤ) * g' i) W' rfl hW' ?_ ?_
    · intro i
      have h0 := hE1 i; rw [hg' i, hB' i, ha' i] at h0
      linear_combination h0
    · rw [ha' 0, ha' 1, ha' 2] at hF1
      linear_combination hF1

/-- **The case `n ≡ 3 (mod 4)`.**  If a prime `p ≥ 5` divides `n` to an odd power, `n = p^(2t+1) n₀` with
`p ∤ n₀`, and `3` is not a square modulo `p` (stated as: `p ∣ 3a² − b²` only if `p ∣ a` and `p ∣ b`), then
`k*(n) ≤ n − 3`. -/
theorem colsLe_three_mod_four_prime {n p t n₀ : ℕ} (h4 : n % 4 = 3)
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnsq3 : ∀ a b : ℤ, (p : ℤ) ∣ 3 * (a * a) - b * b → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)
    (hn : n = p ^ (2 * t + 1) * n₀) (hn0 : ¬ p ∣ n₀) : ColsLe n (n - 3) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 3 + 1 = n - 2 := by omega
  rw [e1] at hD
  obtain ⟨A0, A1, A2, B0, B1, B2, W, hW, hA, hB, hAB⟩ := orth_pair_three h4 D hD
  have h3 := three_colN n
  have hnZ : (n : ℤ) = (p : ℤ) ^ (2 * t + 1) * (n₀ : ℤ) := by exact_mod_cast hn
  have h3p : ¬ (p : ℤ) ∣ 3 := by intro h; have := Int.le_of_dvd (by norm_num) h; omega
  have hp_dvd_S : (p : ℤ) ^ (2 * t + 1) ∣ colN n := by
    have h1 : (p : ℤ) ^ (2 * t + 1) ∣ 3 * colN n := by
      rw [h3, hnZ]; exact Dvd.intro ((n₀ : ℤ) * (((p : ℤ) ^ (2 * t + 1) * (n₀ : ℤ)) ^ 2 - 1)) (by ring)
    have hcop : IsCoprime ((p : ℤ) ^ (2 * t + 1)) 3 :=
      IsCoprime.pow_left ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h3p)
    exact hcop.dvd_of_dvd_mul_left h1
  obtain ⟨S₀, hS₀⟩ := hp_dvd_S
  have hrel : (p : ℤ) ∣ 3 * S₀ + (n₀ : ℤ) := by
    have hmul : (p : ℤ) ^ (2 * t + 1) * (3 * S₀) = (p : ℤ) ^ (2 * t + 1) * ((n₀ : ℤ) * ((n : ℤ) * (n : ℤ) - 1)) := by
      linear_combination -(3 * hS₀) + h3 + ((n : ℤ) * (n : ℤ) - 1) * hnZ
    have h3S0 : 3 * S₀ = (n₀ : ℤ) * ((n : ℤ) * (n : ℤ) - 1) :=
      mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hmul
    have hpn : (p : ℤ) ∣ (n : ℤ) := by rw [hnZ]; exact Dvd.intro ((p : ℤ) ^ (2 * t) * (n₀ : ℤ)) (by ring)
    obtain ⟨q, hq⟩ := hpn
    exact ⟨(n₀ : ℤ) * (p : ℤ) * q * q, by rw [h3S0, hq]; ring⟩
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
  -- Factor p^t out of G i (since p^(2t) | G_i^2)
  have hGd : ∀ i, (p : ℤ) ^ t ∣ G i := by
    intro i
    apply pow_dvd_of_pow_two_mul_dvd_sq hp t (G i)
    have h0 := hEraw i
    rw [hS₀, hnZ] at h0
    have e1 : (p : ℤ) ^ (2 * t + 1) = (p : ℤ) ^ (2 * t) * (p : ℤ) := by ring
    rw [e1] at h0
    exact ⟨(p : ℤ) * S₀ * ((p : ℤ) ^ (2 * t) * (p : ℤ) * S₀) * ((p : ℤ) ^ (2 * t) * (p : ℤ) * (n₀ : ℤ)) * (W * W * (W * W))
        - (p : ℤ) * S₀ * (Av i * Av i + (p : ℤ) ^ (2 * t) * (p : ℤ) * (n₀ : ℤ) * (Bv i * Bv i)),
      by linear_combination h0⟩
  choose Gt hGt using hGd
  have hn0Z : ¬ (p : ℤ) ∣ (n₀ : ℤ) := by exact_mod_cast hn0
  refine no_rep_three_mod_four_prime_aux hp hp5 hnsq3 hn0Z hrel _
    Av (fun i => (p : ℤ) ^ t * Bv i) Gt ((p : ℤ) ^ (2 * t) * (W * W)) rfl
    (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) (mul_ne_zero hW hW)) ?_ ?_
  · intro i
    apply mul_left_cancel₀ (pow_ne_zero (2 * t) (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero))
    have h0 := hEraw i
    rw [hS₀, hnZ, hGt i] at h0
    have e1 : (p : ℤ) ^ (2 * t + 1) = (p : ℤ) ^ (2 * t) * (p : ℤ) := by ring
    rw [e1] at h0
    linear_combination h0
  · dsimp [Av]
    rw [hS₀, hnZ] at hA
    have e1 : (p : ℤ) ^ (2 * t + 1) = (p : ℤ) ^ (2 * t) * (p : ℤ) := by ring
    rw [e1] at hA
    linear_combination (W * W) * hA

/-! ## The primes of the last case: `−3` or `3` is not a square modulo `p` -/

/-- Modulo 3, the number 2 is not a square. -/
theorem two_not_square_mod_three : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by
  rintro ⟨r, hr⟩
  exact (by decide : ∀ r : ZMod 3, ((2 : ℕ) : ZMod 3) ≠ r * r) r hr

/-- Modulo 3, the number 1 is a square. -/
theorem one_square_mod_three : IsSquare ((1 : ℕ) : ZMod 3) := ⟨1, by decide⟩

/-- `3` is not a square modulo a prime `p ≡ 5` or `7 (mod 12)` (quadratic reciprocity). -/
theorem legendreSym_three {p : ℕ} [Fact p.Prime] (h : p % 12 = 5 ∨ p % 12 = 7) :
    legendreSym p 3 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 := two_not_square_mod_three
  have h1 := one_square_mod_three
  have hc : legendreSym p 3 = legendreSym p ((3 : ℕ) : ℤ) := rfl
  rw [hc, legendreSym.eq_neg_one_iff' p]
  rcases h with h | h
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) (by omega) (by norm_num),
      ← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
    exact h2
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) (by omega) (by norm_num)
        (by omega), ← ZMod.natCast_mod p 3, show p % 3 = 1 by omega, not_not]
    exact h1

/-- `−3` is not a square modulo an odd prime `p ≡ 2 (mod 3)` (quadratic reciprocity). -/
theorem legendreSym_neg_three {p : ℕ} [Fact p.Prime] (h2 : p % 2 = 1) (h3 : p % 3 = 2) :
    legendreSym p (-3) = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : p ≠ 2 := by omega
  have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
    rw [← legendreSym.mul]; norm_num
  rw [hmul, legendreSym.at_neg_one hp2]
  rcases (by omega : p % 12 = 5 ∨ p % 12 = 11) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four (by omega), legendreSym_three (Or.inl h)]; norm_num
  · have h3sq : legendreSym p 3 = 1 := by
      have hc : legendreSym p 3 = legendreSym p ((3 : ℕ) : ℤ) := rfl
      rw [hc, legendreSym.eq_one_iff' p (ZMod.prime_ne_zero p 3 (by omega)),
        ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) (by omega) (by norm_num)
          (by omega), ← ZMod.natCast_mod p 3, show p % 3 = 2 by omega]
      exact two_not_square_mod_three
    rw [ZMod.χ₄_nat_three_mod_four (by omega), h3sq]; norm_num

/-- **Theorem 1 (b), the last case.**  Let a prime `p` divide `n` to an odd power, `n = p^(2t+1) n₀` with
`p ∤ n₀`.  If `n ≡ 1 (mod 4)` and `p ≡ 2 (mod 3)`, or `n ≡ 3 (mod 4)` and `p ≡ 5` or `7 (mod 12)`, then
`k*(n) ≤ n − 3`. -/
theorem colsLe_prime_divides {n p t n₀ : ℕ} (hp : p.Prime) (hn : n = p ^ (2 * t + 1) * n₀)
    (hn0 : ¬ p ∣ n₀)
    (h : (n % 4 = 1 ∧ p % 3 = 2) ∨ (n % 4 = 3 ∧ (p % 12 = 5 ∨ p % 12 = 7))) : ColsLe n (n - 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hswap : ∀ {c : ℤ}, legendreSym p c = -1 → ∀ a b : ℤ, (p : ℤ) ∣ b ^ 2 - c * a ^ 2 →
      (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b :=
    fun hl _ _ hab => (legendreSym.prime_dvd_of_eq_neg_one hl hab).symm
  rcases h with ⟨h4, h3⟩ | ⟨h4, h12⟩
  · have hpn : p ∣ n := ⟨p ^ (2 * t) * n₀, by rw [hn]; ring⟩
    have hp2 : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | h2
      · rw [h2] at hpn; omega
      · exact h2
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hn5 : 5 ≤ n := by have := Nat.le_of_dvd (by omega) hpn; omega
    refine colsLe_one_mod_four_prime h4 hn5 hp hp5 (fun a b hab => ?_) hn hn0
    refine hswap (legendreSym_neg_three hp2 h3) a b ?_
    obtain ⟨c, hc⟩ := hab
    exact ⟨c, by linear_combination hc⟩
  · have hp5 : 5 ≤ p := by omega
    refine colsLe_three_mod_four_prime h4 hp hp5 (fun a b hab => ?_) hn hn0
    refine hswap (legendreSym_three h12) a b ?_
    obtain ⟨c, hc⟩ := hab
    exact ⟨-c, by linear_combination -hc⟩

end OLH
