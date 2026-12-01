import Theorem1.ClassesMod24

/-!
# Theorem 1 (b) for `n ≡ 19 (mod 24)`: no design with `n − 2` columns

For `n ≡ 3 (mod 4)` and a design with `n − 2` columns, the cancellation of Section 3 leaves two orthogonal
vectors of `ℚ³` with squared lengths `S n` and `S` (`orth_pair_three`).  With their vector product `g`
they form an orthogonal basis, so `g_i² + S (a_i² + n b_i²) = S² n` for every coordinate `i`.  When a prime
`q ≡ 3 (mod 4)` divides `n − 1` and divides `S` to an odd power, these three equations and
`a · a = S n` have no rational solution, by descent modulo `q` (`no_rep_nineteen`, `no_orth_pair`).
For `n ≡ 19 (mod 24)` such a prime exists.  Proposition 5 is not used.
-/

open Finset

namespace OLHCancel

open OLHDist

theorem dot_three (x y : ℕ → ℚ) : dot 3 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  unfold dot
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]

/-- A rational number times a multiple of its denominator is an integer. -/
theorem exists_int_mul (r : ℚ) (D : ℤ) (h : (r.den : ℤ) ∣ D) : ∃ z : ℤ, (z : ℚ) = r * D := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨r.num * c, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num r]
  ring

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

/-- For `n ≡ 3 (mod 4)`: a design with `n − 2` columns gives two orthogonal integer vectors with three
coordinates and squared lengths `S n W²` and `S W²`, with `W ≠ 0`. -/
theorem orth_pair_three {n : ℕ} (h4 : n % 4 = 3) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ A0 A1 A2 B0 B1 B2 W : ℤ, W ≠ 0 ∧
      A0 * A0 + A1 * A1 + A2 * A2 = colN n * (n : ℤ) * (W * W) ∧
      B0 * B0 + B1 * B1 + B2 * B2 = colN n * (W * W) ∧
      A0 * B0 + A1 * B1 + A2 * B2 = 0 := by
  obtain ⟨M, hM⟩ : ∃ M, n + 1 = 4 * M := ⟨(n + 1) / 4, by omega⟩
  have horth := olh_orth h
  have hsum := olh_sum h
  have hlen : rows.length = n := h.1
  have hSpos : (0 : ℤ) < colN n := colN_pos n (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℚ, S = ((colN n : ℤ) : ℚ) := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := by rw [hS]; exact_mod_cast hSpos.ne'
  obtain ⟨α, β, γ, δ, hL⟩ := Nat.sum_four_squares (colN n).toNat
  have hLq : (α : ℚ) ^ 2 + (β : ℚ) ^ 2 + (γ : ℚ) ^ 2 + (δ : ℚ) ^ 2 = S := by
    have e1 : (((colN n).toNat : ℤ)) = colN n := Int.toNat_of_nonneg hSpos.le
    have e2 : ((α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 : ℕ) : ℤ) = colN n := by rw [hL, e1]
    rw [hS, ← e2]; push_cast; ring
  -- the columns, the all-ones vector and the new coordinate vector, with n + 1 coordinates
  obtain ⟨xq, hxq⟩ : ∃ xq : ℕ → ℕ → ℚ, xq = fun l i => ((ent rows i l : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨one, hone⟩ : ∃ one : ℕ → ℚ, one = fun i => if i < n then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨last, hlast⟩ : ∃ last : ℕ → ℚ, last = fun i => if i = n then 1 else 0 := ⟨_, rfl⟩
  have hentn : ∀ l, ent rows n l = 0 := by
    intro l
    have e0 : rows.getD n [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_eq hlen)]
      rfl
    unfold ent
    rw [e0]
    rfl
  have hxn : ∀ l, xq l n = 0 := by
    intro l
    rw [hxq]
    show ((ent rows n l : ℤ) : ℚ) = 0
    rw [hentn]; simp
  have ho : ∀ i ∈ range n, one i = 1 := by
    intro i hi
    rw [hone]
    show (if i < n then (1 : ℚ) else 0) = 1
    rw [if_pos (mem_range.mp hi)]
  have hon : one n = 0 := by
    rw [hone]
    show (if n < n then (1 : ℚ) else 0) = 0
    rw [if_neg (lt_irrefl n)]
  have hl : ∀ i ∈ range n, last i = 0 := by
    intro i hi
    rw [hlast]
    show (if i = n then (1 : ℚ) else 0) = 0
    rw [if_neg (ne_of_lt (mem_range.mp hi))]
  have hln : last n = 1 := by
    rw [hlast]
    show (if n = n then (1 : ℚ) else 0) = 1
    rw [if_pos rfl]
  have hxx : ∀ l, l < n - 2 → ∀ l', l' < n - 2 →
      dot (n + 1) (xq l) (xq l') = if l = l' then S else 0 := by
    intro l hl' l' hl''
    rw [dot_succ, hxn l, zero_mul, add_zero]
    have := horth l (mem_range.mpr hl') l' (mem_range.mpr hl'')
    have e : dot n (xq l) (xq l') = ((∑ i ∈ range n, ent rows i l * ent rows i l' : ℤ) : ℚ) := by
      rw [hxq]; unfold dot; push_cast; rfl
    rw [e, this, hS]
    split_ifs <;> simp
  have hx1 : ∀ l, l < n - 2 → dot (n + 1) (xq l) one = 0 := by
    intro l hl'
    rw [dot_succ, hon, mul_zero, add_zero]
    have := hsum l (mem_range.mpr hl')
    have e : dot n (xq l) one = ((∑ i ∈ range n, ent rows i l : ℤ) : ℚ) := by
      unfold dot
      rw [sum_congr rfl (fun i hi => by rw [ho i hi, mul_one]), hxq]
      push_cast; rfl
    rw [e, this]; simp
  have hxl : ∀ l, dot (n + 1) (xq l) last = 0 := by
    intro l
    rw [dot_succ, hxn l, zero_mul, add_zero]
    exact sum_eq_zero (fun i hi => by rw [hl i hi, mul_zero])
  have h11 : dot (n + 1) one one = (n : ℚ) := by
    rw [dot_succ, hon, mul_zero, add_zero]
    unfold dot
    rw [sum_congr rfl (fun i hi => by rw [ho i hi, mul_one])]
    simp
  have h1l : dot (n + 1) one last = 0 := by
    rw [dot_succ, hon, zero_mul, add_zero]
    exact sum_eq_zero (fun i hi => by rw [hl i hi, mul_zero])
  have hll : dot (n + 1) last last = 1 := by
    have e : dot n last last = 0 := sum_eq_zero (fun i hi => by rw [hl i hi, mul_zero])
    rw [dot_succ, hln, mul_one, e, zero_add]
  -- cancellation
  have e2 : 3 + (n - 2) = 4 * M := by omega
  obtain ⟨a', b', ha', hb', hab'⟩ := cancel2 (n - 2) 3
    (fun l t => S⁻¹ * quat α β γ δ (xq l) t)
    (fun t => (1 : ℚ) * quat α β γ δ one t)
    (fun t => (1 : ℚ) * quat α β γ δ last t)
    (fun l hl' l' hl'' => by
      rw [e2, dot_smul, dot_quat, hLq, ← hM, hxx l hl' l' hl'']
      split_ifs
      · field_simp
      · simp)
    (fun l hl' => by rw [e2, dot_smul, dot_quat, hLq, ← hM, hx1 l hl']; simp)
    (fun l _ => by rw [e2, dot_smul, dot_quat, hLq, ← hM, hxl l]; simp)
  rw [e2, dot_smul, dot_quat, hLq, ← hM, h11, dot_three] at ha'
  rw [e2, dot_smul, dot_quat, hLq, ← hM, hll, dot_three] at hb'
  rw [e2, dot_smul, dot_quat, hLq, ← hM, h1l, dot_three] at hab'
  rw [hS] at ha' hb'
  -- integers
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = ((a' 0).den : ℤ) * ((a' 1).den : ℤ) * ((a' 2).den : ℤ)
      * (((b' 0).den : ℤ) * ((b' 1).den : ℤ) * ((b' 2).den : ℤ)) := ⟨_, rfl⟩
  have hd : ∀ r : ℚ, (r.den : ℤ) ≠ 0 := fun r => by exact_mod_cast r.den_ne_zero
  have hW0 : W ≠ 0 := by
    rw [hW]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hd _) (hd _)) (hd _))
      (mul_ne_zero (mul_ne_zero (hd _) (hd _)) (hd _))
  obtain ⟨A0, hA0⟩ := exists_int_mul (a' 0) W (by
    rw [hW]; exact Dvd.intro (((a' 1).den : ℤ) * ((a' 2).den : ℤ)
      * (((b' 0).den : ℤ) * ((b' 1).den : ℤ) * ((b' 2).den : ℤ))) (by ring))
  obtain ⟨A1, hA1⟩ := exists_int_mul (a' 1) W (by
    rw [hW]; exact Dvd.intro (((a' 0).den : ℤ) * ((a' 2).den : ℤ)
      * (((b' 0).den : ℤ) * ((b' 1).den : ℤ) * ((b' 2).den : ℤ))) (by ring))
  obtain ⟨A2, hA2⟩ := exists_int_mul (a' 2) W (by
    rw [hW]; exact Dvd.intro (((a' 0).den : ℤ) * ((a' 1).den : ℤ)
      * (((b' 0).den : ℤ) * ((b' 1).den : ℤ) * ((b' 2).den : ℤ))) (by ring))
  obtain ⟨B0, hB0⟩ := exists_int_mul (b' 0) W (by
    rw [hW]; exact Dvd.intro (((a' 0).den : ℤ) * ((a' 1).den : ℤ) * ((a' 2).den : ℤ)
      * (((b' 1).den : ℤ) * ((b' 2).den : ℤ))) (by ring))
  obtain ⟨B1, hB1⟩ := exists_int_mul (b' 1) W (by
    rw [hW]; exact Dvd.intro (((a' 0).den : ℤ) * ((a' 1).den : ℤ) * ((a' 2).den : ℤ)
      * (((b' 0).den : ℤ) * ((b' 2).den : ℤ))) (by ring))
  obtain ⟨B2, hB2⟩ := exists_int_mul (b' 2) W (by
    rw [hW]; exact Dvd.intro (((a' 0).den : ℤ) * ((a' 1).den : ℤ) * ((a' 2).den : ℤ)
      * (((b' 0).den : ℤ) * ((b' 1).den : ℤ))) (by ring))
  refine ⟨A0, A1, A2, B0, B1, B2, W, hW0, ?_, ?_, ?_⟩
  · apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    rw [hA0, hA1, hA2]
    linear_combination ((W : ℚ) * (W : ℚ)) * ha'
  · apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    rw [hB0, hB1, hB2]
    linear_combination ((W : ℚ) * (W : ℚ)) * hb'
  · apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    rw [hA0, hA1, hA2, hB0, hB1, hB2]
    linear_combination ((W : ℚ) * (W : ℚ)) * hab'

/-- **Theorem 1 (b), the class `n ≡ 19 (mod 24)`.**  No orthogonal Latin hypercube has `n` runs and
`n − 2` columns. -/
theorem no_olh_nineteen_two {n : ℕ} (h24 : n % 24 = 19) (rows : List (List ℤ)) :
    ¬ OLH.IsOLH n (n - 2) rows := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 24 * t + 19 := ⟨n / 24, by omega⟩
  have h3 := three_colN (24 * t + 19)
  obtain ⟨q, e, w, hq, hq4, hQe, hw⟩ := OLHForms.exists_prime_three_mod_four (4 * t + 3) (by omega)
  have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hQe' : (4 * (t : ℤ) + 3) = (q : ℤ) ^ (2 * e + 1) * (w : ℤ) := by exact_mod_cast hQe
  have hqQ : (q : ℤ) ∣ 4 * (t : ℤ) + 3 := by
    rw [hQe']; exact Dvd.intro ((q : ℤ) ^ (2 * e) * w) (by ring)
  have hqn : (q : ℤ) ∣ ((24 * t + 19 : ℕ) : ℤ) - 1 := by
    have e1 : ((24 * t + 19 : ℕ) : ℤ) - 1 = (4 * (t : ℤ) + 3) * 6 := by push_cast; ring
    rw [e1]; exact Dvd.dvd.mul_right hqQ 6
  have h2 : ¬ (q : ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  have hnq : ¬ (q : ℤ) ∣ ((24 * t + 19 : ℕ) : ℤ) := by
    intro hd
    have h1 := dvd_sub hd hqn
    have e1 : ((24 * t + 19 : ℕ) : ℤ) - (((24 * t + 19 : ℕ) : ℤ) - 1) = 1 := by ring
    rw [e1] at h1
    exact hprime.not_dvd_one h1
  have hn1 : ¬ (q : ℤ) ∣ 6 * (t : ℤ) + 5 := by
    intro hd
    apply h2
    have hd' : (q : ℤ) ∣ ((24 * t + 19 : ℕ) : ℤ) + 1 := by
      have e1 : ((24 * t + 19 : ℕ) : ℤ) + 1 = (6 * (t : ℤ) + 5) * 4 := by push_cast; ring
      rw [e1]; exact Dvd.dvd.mul_right hd 4
    have h1 := dvd_sub hd' hqn
    have e1 : ((24 * t + 19 : ℕ) : ℤ) + 1 - (((24 * t + 19 : ℕ) : ℤ) - 1) = 2 := by ring
    rwa [e1] at h1
  have hSq : colN (24 * t + 19) = (q : ℤ) ^ (2 * e + 1)
      * ((w : ℤ) * (2 * (2 * 2) * ((24 * t + 19 : ℕ) : ℤ) * (6 * (t : ℤ) + 5))) := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    rw [h3]
    push_cast
    linear_combination (24 * (24 * (t : ℤ) + 19) * (6 * (t : ℤ) + 5)) * hQe'
  have hT : ¬ (q : ℤ) ∣ (w : ℤ) * (2 * (2 * 2) * ((24 * t + 19 : ℕ) : ℤ) * (6 * (t : ℤ) + 5)) := by
    intro hd
    rcases hprime.dvd_or_dvd hd with h | h
    · exact hw (by exact_mod_cast h)
    · rcases hprime.dvd_or_dvd h with h | h
      · rcases hprime.dvd_or_dvd h with h | h
        · rcases hprime.dvd_or_dvd h with h | h
          · exact h2 h
          · rcases hprime.dvd_or_dvd h with h | h <;> exact h2 h
        · exact hnq h
      · exact hn1 h
  intro h
  obtain ⟨A0, A1, A2, B0, B1, B2, W, hW, hA, hB, hAB⟩ := orth_pair_three (by omega) rows h
  rw [hSq] at hA hB
  exact no_orth_pair hq hq4 hqn hT e A0 A1 A2 B0 B1 B2 W hW hA hB hAB

end OLHCancel
