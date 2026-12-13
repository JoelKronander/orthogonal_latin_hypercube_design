import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.IntervalCases
import Theorem1.Parity
import Theorem1.SumOfTwoSquares

/-!
# The table for odd `n`, the cell `M ∈ Σ₂`: a prime that divides `n + 1`

Let `n ≡ 1 (mod 4)`.  A design with `n − 3` columns gives integers with `Y² + S (X₁² + X₂²) = n W²`,
`W ≠ 0` (`rep_three_cols` in `Theorem1/Equations.lean`).  `no_rep_prime` excludes this equation when a
prime `q ≡ 3 (mod 4)` divides `n + 1` and divides `S` to an odd power: `q` divides `n W² − Y²` to an even
power (`even_val`: the parity test of `Theorem1/Parity.lean` with `u = n ≡ −1`) and `S (X₁² + X₂²)` to
an odd power (the parity test with `u = −1`).

* `no_olh_three_of_not_sq_add_sq`: the cell of the table.  If `M = (n + 1) / gcd(n + 1, 3)` is not a sum
  of two squares, some prime `q ≡ 3 (mod 4)` divides `M` to an odd power (the theorem on sums of two
  squares), and `S` is `M` times a divisor of `n (n − 1)` (`colN_eq_M_mul`), so `q` divides `S` to the
  same odd power.
* `no_olh_plus_three`: in the classes `n ≡ 13, 17, 21 (mod 24)` such a prime always exists.
-/

open Finset

namespace OLHCancel

open OLHDist

/-- A prime `q ≡ 3 (mod 4)` that divides `a² + b²` divides `a` and `b`. -/
theorem dvd_of_dvd_sq_add_sq {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {a b : ℤ}
    (h : (q : ℤ) ∣ a * a + b * b) : (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  have : Fact q.Prime := ⟨hq⟩
  have hb : (q : ℤ) ∣ b := by
    by_contra hb
    have hb' : ((b : ℤ) : ZMod q) ≠ 0 := fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp h0)
    have h0 : (((a * a + b * b : ℤ)) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h
    have e : ((a : ℤ) : ZMod q) ^ 2 = -((b : ℤ) : ZMod q) ^ 2 := by
      push_cast at h0
      linear_combination h0
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb' e hq4
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have ha2 : (q : ℤ) ∣ a * a := (dvd_add_left (Dvd.dvd.mul_left hb b)).mp h
  exact ⟨(hprime.dvd_or_dvd ha2).elim id id, hb⟩

/-- **The power of `q` is even.**  Let `q ≡ 3 (mod 4)` be a prime that divides `c + 1`.  If `W` and `Y`
are not both zero, there is an `m` with `q^(2m) ∣ c W² − Y²` and `q^(2m+1) ∤ c W² − Y²`; in particular
`c W² − Y² ≠ 0`.  This is the parity test with `u = c`: modulo `q` it is `−1`, which is not a square. -/
theorem even_val {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {c : ℤ} (hc : (q : ℤ) ∣ c + 1) :
    ∀ (s : ℕ) (W Y : ℤ), W.natAbs + Y.natAbs = s → (W ≠ 0 ∨ Y ≠ 0) →
      ∃ m : ℕ, (q : ℤ) ^ (2 * m) ∣ c * (W * W) - Y * Y ∧
        ¬ (q : ℤ) ^ (2 * m + 1) ∣ c * (W * W) - Y * Y := by
  intro s W Y _ hne
  have hu : ∀ a b : ℤ, (q : ℤ) ∣ a * a - c * (b * b) → (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
    intro a b hab
    obtain ⟨t, ht⟩ := hc
    obtain ⟨k, hk⟩ := hab
    exact dvd_of_dvd_sq_add_sq hq hq4 ⟨k + t * (b * b), by linear_combination hk + (b * b) * ht⟩
  obtain ⟨m, hm, hm'⟩ := OLH.parity_test hq hu _ Y W rfl hne.symm
  have e : c * (W * W) - Y * Y = -(Y * Y - c * (W * W)) := by ring
  refine ⟨m, ?_, ?_⟩
  · rw [e, dvd_neg]; exact hm
  · rw [e, dvd_neg]; exact hm'

/-- Let `q ≡ 3 (mod 4)` be a prime that divides `n + 1` and not `T`.  Then
`Y² + q^(2e+1) T (X₁² + X₂²) = n W²` has no integer solution with `W ≠ 0`: the prime `q` divides
`n W² − Y²` to an even power (`even_val`), and it divides `q^(2e+1) T (X₁² + X₂²)` to an odd power,
because it divides `X₁² + X₂²` to an even power (the parity test with `u = −1`). -/
theorem no_rep_prime {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {n : ℤ} (hn : (q : ℤ) ∣ n + 1)
    {T : ℤ} (hT : ¬ (q : ℤ) ∣ T) (e : ℕ) (X1 X2 Y W : ℤ) (hW : W ≠ 0)
    (h : Y * Y + (q : ℤ) ^ (2 * e + 1) * T * (X1 * X1 + X2 * X2) = n * (W * W)) : False := by
  obtain ⟨m, hm1, hm2⟩ := even_val hq hq4 hn _ W Y rfl (Or.inl hW)
  have hL : n * (W * W) - Y * Y = (q : ℤ) ^ (2 * e + 1) * T * (X1 * X1 + X2 * X2) := by
    linear_combination -h
  by_cases hX : X1 = 0 ∧ X2 = 0
  · obtain ⟨rfl, rfl⟩ := hX
    exact hm2 (by rw [hL]; simp)
  · have hne : X1 ≠ 0 ∨ X2 ≠ 0 := by
      by_cases h1 : X1 = 0
      · exact Or.inr fun h2 => hX ⟨h1, h2⟩
      · exact Or.inl h1
    obtain ⟨m', hm1', hm2'⟩ := even_val hq hq4 (c := -1) (by simp) _ X1 X2 rfl hne
    have e1 : (-1 : ℤ) * (X1 * X1) - X2 * X2 = -(X1 * X1 + X2 * X2) := by ring
    rw [e1, dvd_neg] at hm1' hm2'
    exact OLH.odd_even_clash hq hm1 hm2 hm1' hm2' hT hL

/-- No design with `n − 3` columns when `S = Q R`, `Q ≡ 3 (mod 4)` divides `n + 1`, and no prime
`q ≡ 3 (mod 4)` that divides `n + 1` divides `R`. -/
theorem no_olh_three_of_factor {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) {Q : ℕ} {R : ℤ}
    (hQ4 : Q % 4 = 3) (hQn : (Q : ℤ) ∣ (n : ℤ) + 1) (hS : colN n = (Q : ℤ) * R)
    (hR : ∀ q : ℕ, q.Prime → q % 4 = 3 → (q : ℤ) ∣ (n : ℤ) + 1 → ¬ (q : ℤ) ∣ R)
    (rows : List (List ℤ)) : ¬ OLH.IsOLH n (n - 3) rows := by
  obtain ⟨q, e, w, hq, hq4, hQe, hw⟩ := OLHForms.exists_prime_three_mod_four Q hQ4
  have hqQ : (q : ℤ) ∣ (Q : ℤ) := by
    rw [hQe]; push_cast; exact Dvd.intro ((q : ℤ) ^ (2 * e) * w) (by ring)
  have hqn : (q : ℤ) ∣ (n : ℤ) + 1 := dvd_trans hqQ hQn
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hSq : colN n = (q : ℤ) ^ (2 * e + 1) * ((w : ℤ) * R) := by rw [hS, hQe]; push_cast; ring
  have hT : ¬ (q : ℤ) ∣ (w : ℤ) * R := by
    intro hd
    rcases hprime.dvd_or_dvd hd with h1 | h1
    · exact hw (by exact_mod_cast h1)
    · exact hR q hq hq4 hqn h1
  intro h
  obtain ⟨X1, X2, Y, W, hW, hrep⟩ := rep_three_cols h4 hn5 rows h
  rw [hSq] at hrep
  exact no_rep_prime hq hq4 hqn hT e X1 X2 Y W hW hrep

/-- A prime `q ≡ 3 (mod 4)` that divides `n + 1` divides neither 2, nor a divisor of `n`, nor a divisor
of `n − 1`. -/
theorem not_dvd_aux {q : ℕ} (_hq : q.Prime) (hq4 : q % 4 = 3) {n : ℤ} (hqn : (q : ℤ) ∣ n + 1) :
    ¬ (q : ℤ) ∣ 2 ∧ (∀ d c : ℤ, d * c = n → ¬ (q : ℤ) ∣ d) ∧ (∀ d c : ℤ, d * c = n - 1 → ¬ (q : ℤ) ∣ d) := by
  have h2 : ¬ (q : ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  have h1 : ¬ (q : ℤ) ∣ 1 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  refine ⟨h2, fun d c hdc hd => ?_, fun d c hdc hd => ?_⟩
  · have hn' : (q : ℤ) ∣ n := by rw [← hdc]; exact Dvd.dvd.mul_right hd c
    apply h1
    have := dvd_sub hqn hn'
    simpa using this
  · have hn' : (q : ℤ) ∣ n - 1 := by rw [← hdc]; exact Dvd.dvd.mul_right hd c
    apply h2
    have := dvd_sub hqn hn'
    have e : n + 1 - (n - 1) = 2 := by ring
    rwa [e] at this

/-- **The classes `n ≡ 13, 17, 21 (mod 24)`.**  No orthogonal Latin hypercube has `n`
runs and `n − 3` columns. -/
theorem no_olh_plus_three {n : ℕ} (h : n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 21)
    (rows : List (List ℤ)) : ¬ OLH.IsOLH n (n - 3) rows := by
  have h3 := three_colN n
  rcases h with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 24 * t + 13 := ⟨n / 24, by omega⟩
    refine no_olh_three_of_factor (Q := 12 * t + 7) (R := 8 * ((24 * t + 13 : ℕ) : ℤ) * (2 * (t : ℤ) + 1))
      (by omega) (by omega) (by omega) ⟨2, by push_cast; ring⟩ ?_ ?_ rows
    · apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]; push_cast; ring
    · intro q hq hq4 hqn hd
      obtain ⟨n2, nn, nm⟩ := not_dvd_aux hq hq4 hqn
      have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      rcases hprime.dvd_or_dvd hd with h1 | h1
      · rcases hprime.dvd_or_dvd h1 with h1 | h1
        · have e : (8 : ℤ) = 2 * (2 * 2) := by norm_num
          rw [e] at h1
          rcases hprime.dvd_or_dvd h1 with h1 | h1
          · exact n2 h1
          · rcases hprime.dvd_or_dvd h1 with h1 | h1 <;> exact n2 h1
        · exact nn _ 1 (mul_one _) h1
      · exact nm _ 12 (by push_cast; ring) h1
  · obtain ⟨t, rfl⟩ : ∃ t, n = 24 * t + 17 := ⟨n / 24, by omega⟩
    refine no_olh_three_of_factor (Q := 4 * t + 3) (R := 16 * ((24 * t + 17 : ℕ) : ℤ) * (3 * (t : ℤ) + 2))
      (by omega) (by omega) (by omega) ⟨6, by push_cast; ring⟩ ?_ ?_ rows
    · apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]; push_cast; ring
    · intro q hq hq4 hqn hd
      obtain ⟨n2, nn, nm⟩ := not_dvd_aux hq hq4 hqn
      have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      rcases hprime.dvd_or_dvd hd with h1 | h1
      · rcases hprime.dvd_or_dvd h1 with h1 | h1
        · have e : (16 : ℤ) = 2 * (2 * (2 * 2)) := by norm_num
          rw [e] at h1
          rcases hprime.dvd_or_dvd h1 with h1 | h1
          · exact n2 h1
          · rcases hprime.dvd_or_dvd h1 with h1 | h1
            · exact n2 h1
            · rcases hprime.dvd_or_dvd h1 with h1 | h1 <;> exact n2 h1
        · exact nn _ 1 (mul_one _) h1
      · exact nm _ 8 (by push_cast; ring) h1
  · obtain ⟨t, rfl⟩ : ∃ t, n = 24 * t + 21 := ⟨n / 24, by omega⟩
    refine no_olh_three_of_factor (Q := 12 * t + 11) (R := 8 * (8 * (t : ℤ) + 7) * (6 * (t : ℤ) + 5))
      (by omega) (by omega) (by omega) ⟨2, by push_cast; ring⟩ ?_ ?_ rows
    · apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]; push_cast; ring
    · intro q hq hq4 hqn hd
      obtain ⟨n2, nn, nm⟩ := not_dvd_aux hq hq4 hqn
      have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      rcases hprime.dvd_or_dvd hd with h1 | h1
      · rcases hprime.dvd_or_dvd h1 with h1 | h1
        · have e : (8 : ℤ) = 2 * (2 * 2) := by norm_num
          rw [e] at h1
          rcases hprime.dvd_or_dvd h1 with h1 | h1
          · exact n2 h1
          · rcases hprime.dvd_or_dvd h1 with h1 | h1 <;> exact n2 h1
        · exact nn _ 3 (by push_cast; ring) h1
      · exact nm _ 4 (by push_cast; ring) h1

end OLHCancel

/-! ## The cell `M ∈ Σ₂` in general -/

namespace OLH

/-- A positive integer that is not a sum of two squares is divisible to an odd power by some prime
`q ≡ 3 (mod 4)`. -/
theorem exists_prime_of_not_sq_add_sq {M : ℕ} (hM0 : M ≠ 0) (h : ¬ ∃ a b : ℕ, M = a ^ 2 + b ^ 2) :
    ∃ q e w : ℕ, q.Prime ∧ q % 4 = 3 ∧ M = q ^ (2 * e + 1) * w ∧ ¬ q ∣ w := by
  rw [sq_add_sq_iff_even] at h
  obtain ⟨q, hq, hq4, hodd⟩ : ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ ¬ Even (multiplicity q M) := by
    by_contra hcon
    apply h
    intro q hq hq4
    by_contra hne
    exact hcon ⟨q, hq, hq4, hne⟩
  obtain ⟨a, w, hw, hMw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM0 q hq.ne_one
  have hmult : multiplicity q M = a := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [hMw]; exact Dvd.intro _ rfl
    · rw [hMw, pow_succ]
      intro hd
      exact hw ((Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp hd)
  rw [hmult] at hodd
  have ha : a % 2 = 1 := by
    rcases Nat.even_or_odd a with he | ho
    · exact absurd he hodd
    · exact Nat.odd_iff.mp ho
  refine ⟨q, a / 2, w, hq, hq4, ?_, hw⟩
  have e2 : 2 * (a / 2) + 1 = a := by omega
  rw [e2]
  exact hMw

end OLH

namespace OLHCancel

open OLHDist

/-- The squared length of a column is `M C`, where `M = (n + 1) / gcd(n + 1, 3)` and `C` is a product
of a divisor of `n` and a divisor of `n − 1`. -/
theorem colN_eq_M_mul (n : ℕ) :
    ∃ d₁ c₁ d₂ c₂ : ℤ, d₁ * c₁ = (n : ℤ) ∧ d₂ * c₂ = (n : ℤ) - 1 ∧
      colN n = (((n + 1) / Nat.gcd (n + 1) 3 : ℕ) : ℤ) * (d₁ * d₂) := by
  have h3 := three_colN n
  have hg : Nat.gcd (n + 1) 3 ∣ n + 1 := Nat.gcd_dvd_left _ _
  have hMg : (n + 1) / Nat.gcd (n + 1) 3 * Nat.gcd (n + 1) 3 = n + 1 := Nat.div_mul_cancel hg
  rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right (n + 1) 3) with hg1 | hg3
  · -- 3 does not divide n + 1, so it divides n or n - 1
    rw [hg1, mul_one] at hMg
    have hmod : (n + 1) % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ n + 1 := Nat.dvd_of_mod_eq_zero h0
      have := Nat.gcd_eq_right h3d
      omega
    have hMz : (((n + 1) / Nat.gcd (n + 1) 3 : ℕ) : ℤ) = (n : ℤ) + 1 := by
      rw [hg1]; push_cast; simp
    rw [hMz]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1) with h0 | h1
    · obtain ⟨c, hc⟩ : ∃ c, n = 3 * c := ⟨n / 3, by omega⟩
      have hcz : (n : ℤ) = 3 * (c : ℤ) := by exact_mod_cast hc
      refine ⟨(c : ℤ), 3, (n : ℤ) - 1, 1, by rw [hcz]; ring, by ring, ?_⟩
      apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]
      linear_combination ((n : ℤ) ^ 2 - 1) * hcz
    · obtain ⟨c, hc⟩ : ∃ c, n = 3 * c + 1 := ⟨n / 3, by omega⟩
      have hcz : (n : ℤ) - 1 = 3 * (c : ℤ) := by rw [hc]; push_cast; ring
      refine ⟨(n : ℤ), 1, (c : ℤ), 3, by ring, by rw [hcz]; ring, ?_⟩
      apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [h3]
      linear_combination (n : ℤ) * ((n : ℤ) + 1) * hcz
  · -- 3 divides n + 1
    rw [hg3] at hMg
    have hMz : (n : ℤ) + 1 = (((n + 1) / Nat.gcd (n + 1) 3 : ℕ) : ℤ) * 3 := by
      rw [hg3]; exact_mod_cast hMg.symm
    refine ⟨(n : ℤ), 1, (n : ℤ) - 1, 1, by ring, by ring, ?_⟩
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    rw [h3]
    linear_combination (n : ℤ) * ((n : ℤ) - 1) * hMz

/-- **The cell `M ∈ Σ₂`.**  Let `n ≡ 1 (mod 4)`.  If `M = (n + 1) / gcd(n + 1, 3)` is not a
sum of two squares, no orthogonal Latin hypercube has `n` runs and `n − 3` columns. -/
theorem no_olh_three_of_not_sq_add_sq {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n)
    (hM : ¬ ∃ a b : ℕ, (n + 1) / Nat.gcd (n + 1) 3 = a ^ 2 + b ^ 2)
    (rows : List (List ℤ)) : ¬ OLH.IsOLH n (n - 3) rows := by
  have hg : Nat.gcd (n + 1) 3 ∣ n + 1 := Nat.gcd_dvd_left _ _
  have hMg : (n + 1) / Nat.gcd (n + 1) 3 * Nat.gcd (n + 1) 3 = n + 1 := Nat.div_mul_cancel hg
  have hM0 : (n + 1) / Nat.gcd (n + 1) 3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hMg
    omega
  obtain ⟨q, e, w, hq, hq4, hMe, hw⟩ := OLH.exists_prime_of_not_sq_add_sq hM0 hM
  have hqM : q ∣ (n + 1) / Nat.gcd (n + 1) 3 := by
    rw [hMe, pow_succ]
    exact Dvd.intro_left (q ^ (2 * e) * w) (by ring)
  have hqn : (q : ℤ) ∣ (n : ℤ) + 1 := by
    have hd : q ∣ n + 1 := by rw [← hMg]; exact Dvd.dvd.mul_right hqM _
    exact_mod_cast hd
  obtain ⟨d₁, c₁, d₂, c₂, hd₁, hd₂, hC⟩ := colN_eq_M_mul n
  obtain ⟨_, nn, nm⟩ := not_dvd_aux hq hq4 hqn
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hSq : colN n = (q : ℤ) ^ (2 * e + 1) * ((w : ℤ) * (d₁ * d₂)) := by
    rw [hC, hMe]; push_cast; ring
  have hT : ¬ (q : ℤ) ∣ (w : ℤ) * (d₁ * d₂) := by
    intro hd
    rcases hprime.dvd_or_dvd hd with h1 | h1
    · exact hw (by exact_mod_cast h1)
    · rcases hprime.dvd_or_dvd h1 with h1 | h1
      · exact nn d₁ c₁ hd₁ h1
      · exact nm d₂ c₂ hd₂ h1
  intro h
  obtain ⟨X1, X2, Y, W, hW, hrep⟩ := rep_three_cols h4 hn5 rows h
  rw [hSq] at hrep
  exact no_rep_prime hq hq4 hqn hT e X1 X2 Y W hW hrep

end OLHCancel
