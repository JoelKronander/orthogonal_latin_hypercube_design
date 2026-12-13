import Theorem1.PrimeDividesNPlusOne

/-!
# A prime that divides `n − 1` (not used by the paper)

For `n ≡ 3 (mod 4)` and a design with `n − 2` columns, `orth_pair_three` (`Theorem1/Equations.lean`) gives
two orthogonal integer vectors with three coordinates and squared lengths `S n W²` and `S W²`.  If a
prime `q ≡ 3 (mod 4)` divides `n − 1` and divides `S` to an odd power, there are no such vectors, by
descent modulo `q` (`no_rep_nineteen`, `no_orth_pair`).

The paper does not use this bound, and neither does the table of `OddBounds.lean`: there the class
`n ≡ 19 (mod 24)` follows from the cells with a prime `p` (`no_olh_nineteen_two` in
`Theorem1/Classes.lean`).  `TighterBounds.lean` uses `no_orth_pair`.
-/

open Finset

namespace OLHCancel

open OLHDist

/-- Let `q ≡ 3 (mod 4)` be a prime that divides `n − 1` and not `T`, and put `S = q^(2e+1) T`.  Then
the equations `G_i² + S (A_i² + n B_i²) = S² n W²` for `i = 0, 1, 2` and `A_0² + A_1² + A_2² = S n W²`
have no integer solution with `W ≠ 0`. -/
theorem no_rep_nineteen {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {n : ℤ} (hn : (q : ℤ) ∣ n - 1)
    {T : ℤ} (hT : ¬ (q : ℤ) ∣ T) : ∀ (e m : ℕ) (A B G : Fin 3 → ℤ) (W : ℤ), W.natAbs = m → W ≠ 0 →
      (∀ i, G i * G i + (q : ℤ) ^ (2 * e + 1) * T * (A i * A i + n * (B i * B i))
        = (q : ℤ) ^ (2 * e + 1) * T * ((q : ℤ) ^ (2 * e + 1) * T) * n * (W * W)) →
      A 0 * A 0 + A 1 * A 1 + A 2 * A 2 = (q : ℤ) ^ (2 * e + 1) * T * n * (W * W) → False := by
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq0 : (q : ℤ) ≠ 0 := hprime.ne_zero
  have hqn : ¬ (q : ℤ) ∣ n := by
    intro h
    have h1 := dvd_sub h hn
    have e1 : n - (n - 1) = 1 := by ring
    rw [e1] at h1
    exact hprime.not_dvd_one h1
  intro e
  induction e with
  | zero =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro A B G W hm hW hE hF
      simp only [show 2 * 0 + 1 = 1 from rfl, pow_one] at hE hF
      have hG : ∀ i, (q : ℤ) ∣ G i := by
        intro i
        have h1 : (q : ℤ) ∣ G i * G i :=
          ⟨T * ((q : ℤ) * T) * n * (W * W) - T * (A i * A i + n * (B i * B i)), by
            linear_combination hE i⟩
        exact (hprime.dvd_or_dvd h1).elim id id
      choose G' hG' using hG
      have hAB : ∀ i, (q : ℤ) ∣ A i ∧ (q : ℤ) ∣ B i := by
        intro i
        apply dvd_of_dvd_sq_add_sq hq hq4
        have h1 : T * (A i * A i + n * (B i * B i))
            = (q : ℤ) * (T * T * n * (W * W) - G' i * G' i) := by
          apply mul_left_cancel₀ hq0
          have h0 := hE i
          rw [hG' i] at h0
          linear_combination h0
        have h2 : (q : ℤ) ∣ A i * A i + n * (B i * B i) :=
          (hprime.dvd_or_dvd (⟨_, h1⟩ : (q : ℤ) ∣ T * (A i * A i + n * (B i * B i)))).resolve_left hT
        obtain ⟨t, ht⟩ := hn
        obtain ⟨u, hu⟩ := h2
        exact ⟨u - t * (B i * B i), by linear_combination hu - (B i * B i) * ht⟩
      choose A' hA' using fun i => (hAB i).1
      choose B' hB' using fun i => (hAB i).2
      have hWd : (q : ℤ) ∣ W := by
        have h1 : T * n * (W * W) = (q : ℤ) * (A' 0 * A' 0 + A' 1 * A' 1 + A' 2 * A' 2) := by
          apply mul_left_cancel₀ hq0
          rw [hA' 0, hA' 1, hA' 2] at hF
          linear_combination -hF
        have h2 : (q : ℤ) ∣ T * n * (W * W) := ⟨_, h1⟩
        have h3 := (hprime.dvd_or_dvd h2).resolve_left
          (fun h => (hprime.dvd_or_dvd h).elim hT hqn)
        exact (hprime.dvd_or_dvd h3).elim id id
      obtain ⟨W', rfl⟩ := hWd
      have hW' : W' ≠ 0 := by rintro rfl; exact hW (by simp)
      have hlt : W'.natAbs < m := by
        rw [← hm, Int.natAbs_mul, Int.natAbs_natCast]
        have h2' := hq.two_le
        have hpos := Int.natAbs_pos.mpr hW'
        nlinarith
      refine ih _ hlt A' B' G' W' rfl hW' ?_ ?_
      · intro i
        rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
        apply mul_left_cancel₀ (mul_ne_zero hq0 hq0)
        have h0 := hE i
        rw [hG' i, hA' i, hB' i] at h0
        linear_combination h0
      · rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
        apply mul_left_cancel₀ (mul_ne_zero hq0 hq0)
        rw [hA' 0, hA' 1, hA' 2] at hF
        linear_combination hF
  | succ e ihe =>
    intro m A B G W _ hW hE hF
    have e1 : (q : ℤ) ^ (2 * (e + 1) + 1) = (q : ℤ) * (q : ℤ) * (q : ℤ) ^ (2 * e + 1) := by ring
    rw [e1] at hF
    have hG : ∀ i, (q : ℤ) ∣ G i := by
      intro i
      have h0 := hE i
      rw [e1] at h0
      have h1 : (q : ℤ) ∣ G i * G i :=
        ⟨(q : ℤ) * (q : ℤ) ^ (2 * e + 1) * T * ((q : ℤ) * (q : ℤ) * (q : ℤ) ^ (2 * e + 1) * T) * n * (W * W)
          - (q : ℤ) * (q : ℤ) ^ (2 * e + 1) * T * (A i * A i + n * (B i * B i)), by
          linear_combination h0⟩
      exact (hprime.dvd_or_dvd h1).elim id id
    choose G' hG' using hG
    refine ihe _ A B G' ((q : ℤ) * W) rfl (mul_ne_zero hq0 hW) ?_ ?_
    · intro i
      apply mul_left_cancel₀ (mul_ne_zero hq0 hq0)
      have h0 := hE i
      rw [e1, hG' i] at h0
      linear_combination h0
    · linear_combination hF

/-- Let `q ≡ 3 (mod 4)` be a prime that divides `n − 1` and not `T`, and put `S = q^(2e+1) T`.  There are
no integer vectors `A`, `B` with three coordinates and `W ≠ 0` such that `A · A = S n W²`,
`B · B = S W²` and `A · B = 0`. -/
theorem no_orth_pair {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) {n : ℤ} (hn : (q : ℤ) ∣ n - 1)
    {T : ℤ} (hT : ¬ (q : ℤ) ∣ T) (e : ℕ) (A0 A1 A2 B0 B1 B2 W : ℤ) (hW : W ≠ 0)
    (hA : A0 * A0 + A1 * A1 + A2 * A2 = (q : ℤ) ^ (2 * e + 1) * T * n * (W * W))
    (hB : B0 * B0 + B1 * B1 + B2 * B2 = (q : ℤ) ^ (2 * e + 1) * T * (W * W))
    (hAB : A0 * B0 + A1 * B1 + A2 * B2 = 0) : False := by
  refine no_rep_nineteen hq hq4 hn hT e _ ![W * A0, W * A1, W * A2] ![W * B0, W * B1, W * B2]
    ![A1 * B2 - A2 * B1, A2 * B0 - A0 * B2, A0 * B1 - A1 * B0] (W * W) rfl (mul_ne_zero hW hW) ?_ ?_
  · have h0 : (A1 * B2 - A2 * B1) * (A1 * B2 - A2 * B1)
        + (q : ℤ) ^ (2 * e + 1) * T * (W * A0 * (W * A0) + n * (W * B0 * (W * B0)))
        = (q : ℤ) ^ (2 * e + 1) * T * ((q : ℤ) ^ (2 * e + 1) * T) * n * (W * W * (W * W)) := by
      linear_combination (B0 * B0 + B1 * B1 + B2 * B2 - B0 * B0) * hA
        + ((q : ℤ) ^ (2 * e + 1) * T * n * (W * W) - A0 * A0) * hB
        - (A1 * B1 + A2 * B2 - A0 * B0) * hAB
    have h1 : (A2 * B0 - A0 * B2) * (A2 * B0 - A0 * B2)
        + (q : ℤ) ^ (2 * e + 1) * T * (W * A1 * (W * A1) + n * (W * B1 * (W * B1)))
        = (q : ℤ) ^ (2 * e + 1) * T * ((q : ℤ) ^ (2 * e + 1) * T) * n * (W * W * (W * W)) := by
      linear_combination (B0 * B0 + B1 * B1 + B2 * B2 - B1 * B1) * hA
        + ((q : ℤ) ^ (2 * e + 1) * T * n * (W * W) - A1 * A1) * hB
        - (A0 * B0 + A2 * B2 - A1 * B1) * hAB
    have h2 : (A0 * B1 - A1 * B0) * (A0 * B1 - A1 * B0)
        + (q : ℤ) ^ (2 * e + 1) * T * (W * A2 * (W * A2) + n * (W * B2 * (W * B2)))
        = (q : ℤ) ^ (2 * e + 1) * T * ((q : ℤ) ^ (2 * e + 1) * T) * n * (W * W * (W * W)) := by
      linear_combination (B0 * B0 + B1 * B1 + B2 * B2 - B2 * B2) * hA
        + ((q : ℤ) ^ (2 * e + 1) * T * n * (W * W) - A2 * A2) * hB
        - (A0 * B0 + A1 * B1 - A2 * B2) * hAB
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · show W * A0 * (W * A0) + W * A1 * (W * A1) + W * A2 * (W * A2)
      = (q : ℤ) ^ (2 * e + 1) * T * n * (W * W * (W * W))
    linear_combination (W * W) * hA

end OLHCancel
