import Theorem1.Equations

/-!
# The parity test and the three vectors of a plane

* `parity_test`: let `u` be an integer that is not a square modulo the prime `p`, stated as: `p`
  divides `a² − u b²` only if it divides `a` and `b`.  If `X` and `Y` are not both zero, then `p`
  divides `X² − u Y²` to an even power, and `X² − u Y²` is not zero.  (For rational `x` and `y` this
  is the parity test of Section 3 of the paper, after clearing denominators.)
* `sq_even_val`: `p` divides a nonzero square to an even power.
* `odd_even_clash`: so a number that `p` divides to an even power is not `p^(2t+1) K L` with `p ∤ K`
  and `L` divisible by `p` to an even power.
* `no_pair_of_prime`: the argument with three vectors of a plane.  Let `p ≥ 5` divide `n` to an odd
  power, and let 3 not be a square modulo `p`.  Then there are no two orthogonal vectors `G` and `H`
  with three integer coordinates and squared lengths `n W²` and `S W²`, `W ≠ 0`.  For the plane that
  they span is orthogonal to an integer vector `(a, b, c)` whose entries `p` does not all divide; one
  of `(−b, a, 0)`, `(0, −c, b)`, `(c, 0, −a)` has a squared length that `p` does not divide
  (`three_vectors`); it lies in the plane, so its squared length `Q` satisfies
  `Q n S W² = S X² + n Y²` (`plane_identity`), which the parity test excludes.
-/

namespace OLH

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

/-! ## The parity test -/

/-- **The parity test.**  Let `u` not be a square modulo the prime `p`: `p` divides `a² − u b²` only if
it divides `a` and `b`.  If `X` and `Y` are not both zero, there is an `m` with `p^(2m) ∣ X² − u Y²` and
`p^(2m+1) ∤ X² − u Y²`; in particular `X² − u Y² ≠ 0`. -/
theorem parity_test {p : ℕ} (hp : p.Prime) {u : ℤ}
    (hu : ∀ a b : ℤ, (p : ℤ) ∣ a * a - u * (b * b) → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) :
    ∀ (s : ℕ) (X Y : ℤ), X.natAbs + Y.natAbs = s → (X ≠ 0 ∨ Y ≠ 0) →
      ∃ m : ℕ, (p : ℤ) ^ (2 * m) ∣ X * X - u * (Y * Y) ∧
        ¬ (p : ℤ) ^ (2 * m + 1) ∣ X * X - u * (Y * Y) := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro X Y hs hne
    by_cases hd : (p : ℤ) ∣ X * X - u * (Y * Y)
    · obtain ⟨⟨X', rfl⟩, ⟨Y', rfl⟩⟩ := hu X Y hd
      have hne' : X' ≠ 0 ∨ Y' ≠ 0 := by
        rcases hne with h | h
        · left; rintro rfl; exact h (by simp)
        · right; rintro rfl; exact h (by simp)
      have hlt : X'.natAbs + Y'.natAbs < s := by
        rw [← hs, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
        have h2' := hp.two_le
        have hX := Nat.mul_le_mul_right X'.natAbs h2'
        have hY := Nat.mul_le_mul_right Y'.natAbs h2'
        rcases hne' with h | h
        · have := Int.natAbs_pos.mpr h
          omega
        · have := Int.natAbs_pos.mpr h
          omega
      obtain ⟨m, hm1, hm2⟩ := ih _ hlt X' Y' rfl hne'
      have e : (p : ℤ) * X' * ((p : ℤ) * X') - u * ((p : ℤ) * Y' * ((p : ℤ) * Y'))
          = (p : ℤ) ^ 2 * (X' * X' - u * (Y' * Y')) := by ring
      refine ⟨m + 1, ?_, ?_⟩
      · rw [e, show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
        exact mul_dvd_mul_left _ hm1
      · intro hdiv
        rw [e, show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by ring, pow_add] at hdiv
        exact hm2 ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).mp hdiv)
    · exact ⟨0, by simp, by simpa using hd⟩

/-- A prime divides a nonzero square to an even power. -/
theorem sq_even_val {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    ∃ m : ℕ, (p : ℤ) ^ (2 * m) ∣ z * z ∧ ¬ (p : ℤ) ^ (2 * m + 1) ∣ z * z := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  obtain ⟨v, z₀, hz₀, hzeq⟩ := exists_prime_pow_mul hp _ z rfl hz
  have e : z * z = (p : ℤ) ^ (2 * v) * (z₀ * z₀) := by rw [hzeq]; ring
  refine ⟨v, ⟨z₀ * z₀, e⟩, ?_⟩
  intro hd
  rw [e, pow_succ] at hd
  have h1 : (p : ℤ) ∣ z₀ * z₀ := (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp hd
  exact hz₀ ((hprime.dvd_or_dvd h1).elim id id)

/-- **Even against odd.**  If `p` divides `L₁` and `L₂` to even powers and does not divide `K`, then
`L₁ ≠ p^(2t+1) K L₂`. -/
theorem odd_even_clash {p : ℕ} (hp : p.Prime) {L1 L2 K : ℤ} {m1 m2 t : ℕ}
    (h1 : (p : ℤ) ^ (2 * m1) ∣ L1) (h1' : ¬ (p : ℤ) ^ (2 * m1 + 1) ∣ L1)
    (h2 : (p : ℤ) ^ (2 * m2) ∣ L2) (h2' : ¬ (p : ℤ) ^ (2 * m2 + 1) ∣ L2)
    (hK : ¬ (p : ℤ) ∣ K) (hL : L1 = (p : ℤ) ^ (2 * t + 1) * K * L2) : False := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  rw [hL] at h1 h1'
  have hR1 : (p : ℤ) ^ (2 * t + 1 + 2 * m2) ∣ (p : ℤ) ^ (2 * t + 1) * K * L2 := by
    rw [pow_add, mul_assoc]
    exact mul_dvd_mul_left _ (Dvd.dvd.mul_left h2 K)
  have hR2 : ¬ (p : ℤ) ^ (2 * t + 1 + (2 * m2 + 1)) ∣ (p : ℤ) ^ (2 * t + 1) * K * L2 := by
    intro hd
    rw [pow_add, mul_assoc] at hd
    have hd' := (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp hd
    exact h2' (hprime.pow_dvd_of_dvd_mul_left _ hK hd')
  rcases Nat.lt_or_ge (2 * m1) (2 * t + 1 + 2 * m2) with hlt | hge
  · exact h1' (dvd_trans (pow_dvd_pow _ (by omega)) hR1)
  · exact hR2 (dvd_trans (pow_dvd_pow _ (by omega)) h1)

/-! ## Three vectors of a plane -/

/-- A nonzero integer vector is a power of `p` times a vector whose entries `p` does not all divide. -/
theorem exists_primitive {p : ℕ} (hp : p.Prime) :
    ∀ (s : ℕ) (a b c : ℤ), a.natAbs + b.natAbs + c.natAbs = s → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∃ (e : ℕ) (a' b' c' : ℤ), a = (p : ℤ) ^ e * a' ∧ b = (p : ℤ) ^ e * b' ∧ c = (p : ℤ) ^ e * c' ∧
        ¬ ((p : ℤ) ∣ a' ∧ (p : ℤ) ∣ b' ∧ (p : ℤ) ∣ c') := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b c hs hne
    by_cases hd : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c
    · obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := hd
      have hne' : a' ≠ 0 ∨ b' ≠ 0 ∨ c' ≠ 0 := by
        rcases hne with h | h | h
        · left; rintro rfl; exact h (by simp)
        · right; left; rintro rfl; exact h (by simp)
        · right; right; rintro rfl; exact h (by simp)
      have hlt : a'.natAbs + b'.natAbs + c'.natAbs < s := by
        rw [← hs, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
        have h2' := hp.two_le
        have ha := Nat.mul_le_mul_right a'.natAbs h2'
        have hb := Nat.mul_le_mul_right b'.natAbs h2'
        have hc := Nat.mul_le_mul_right c'.natAbs h2'
        rcases hne' with h | h | h
        · have := Int.natAbs_pos.mpr h
          omega
        · have := Int.natAbs_pos.mpr h
          omega
        · have := Int.natAbs_pos.mpr h
          omega
      obtain ⟨e, a'', b'', c'', ha, hb, hc, hprim⟩ := ih _ hlt a' b' c' rfl hne'
      exact ⟨e + 1, a'', b'', c'', by rw [ha]; ring, by rw [hb]; ring, by rw [hc]; ring, hprim⟩
    · exact ⟨0, a, b, c, by simp, by simp, by simp, hd⟩

/-- **The three vectors.**  Let the odd prime `p` not divide all of `a`, `b`, `c`.  Then one of the
vectors `(−b, a, 0)`, `(0, −c, b)`, `(c, 0, −a)`, which are orthogonal to `(a, b, c)`, has a squared
length that `p` does not divide: if `p` divided `a² + b²`, `b² + c²` and `c² + a²`, it would divide
`2a²`, `2b²` and `2c²`. -/
theorem three_vectors {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {a b c : ℤ}
    (h : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c)) :
    ∃ v0 v1 v2 : ℤ, v0 * a + v1 * b + v2 * c = 0 ∧ ¬ (p : ℤ) ∣ v0 * v0 + v1 * v1 + v2 * v2 := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  have key : ∀ x y z : ℤ, (p : ℤ) ∣ x * x + y * y → (p : ℤ) ∣ y * y + z * z →
      (p : ℤ) ∣ z * z + x * x → (p : ℤ) ∣ x := by
    intro x y z hxy hyz hzx
    have hd : (p : ℤ) ∣ 2 * (x * x) := by
      have h := dvd_sub (dvd_add hxy hzx) hyz
      have e : x * x + y * y + (z * z + x * x) - (y * y + z * z) = 2 * (x * x) := by ring
      rwa [e] at h
    rcases hprime.dvd_or_dvd hd with hd | hd
    · exact absurd hd h2
    · exact (hprime.dvd_or_dvd hd).elim id id
  by_cases h1 : (p : ℤ) ∣ a * a + b * b
  · by_cases h2' : (p : ℤ) ∣ b * b + c * c
    · by_cases h3 : (p : ℤ) ∣ c * c + a * a
      · exact absurd ⟨key a b c h1 h2' h3, key b c a h2' h3 h1, key c a b h3 h1 h2'⟩ h
      · refine ⟨c, 0, -a, by ring, ?_⟩
        have e : c * c + 0 * 0 + -a * -a = c * c + a * a := by ring
        rw [e]; exact h3
    · refine ⟨0, -c, b, by ring, ?_⟩
      have e : (0 : ℤ) * 0 + -c * -c + b * b = b * b + c * c := by ring
      rw [e]; exact h2'
  · refine ⟨-b, a, 0, by ring, ?_⟩
    have e : -b * -b + a * a + 0 * 0 = a * a + b * b := by ring
    rw [e]; exact h1

/-- A vector `v` of the plane spanned by two orthogonal vectors `G` and `H`: its squared length times
`|G|² |H|²` is `(v · G)² |H|² + (v · H)² |G|²`.  "In the plane" is stated as: orthogonal to the vector
product of `G` and `H`. -/
theorem plane_identity (G0 G1 G2 H0 H1 H2 v0 v1 v2 g s : ℤ)
    (hG : G0 * G0 + G1 * G1 + G2 * G2 = g) (hH : H0 * H0 + H1 * H1 + H2 * H2 = s)
    (hGH : G0 * H0 + G1 * H1 + G2 * H2 = 0)
    (hv : v0 * (G1 * H2 - G2 * H1) + v1 * (G2 * H0 - G0 * H2) + v2 * (G0 * H1 - G1 * H0) = 0) :
    (v0 * v0 + v1 * v1 + v2 * v2) * g * s
      = (v0 * G0 + v1 * G1 + v2 * G2) ^ 2 * s + (v0 * H0 + v1 * H1 + v2 * H2) ^ 2 * g := by
  linear_combination
    (-(v0 * v0 + v1 * v1 + v2 * v2) * s + (v0 * H0 + v1 * H1 + v2 * H2) ^ 2) * hG
    + (-(v0 * v0 + v1 * v1 + v2 * v2) * (G0 * G0 + G1 * G1 + G2 * G2)
        + (v0 * G0 + v1 * G1 + v2 * G2) ^ 2) * hH
    + ((v0 * v0 + v1 * v1 + v2 * v2) * (G0 * H0 + G1 * H1 + G2 * H2)
        - 2 * (v0 * G0 + v1 * G1 + v2 * G2) * (v0 * H0 + v1 * H1 + v2 * H2)) * hGH
    + (v0 * (G1 * H2 - G2 * H1) + v1 * (G2 * H0 - G0 * H2) + v2 * (G0 * H1 - G1 * H0)) * hv

/-- **The argument with three vectors of a plane.**  Let a prime `p ≥ 5` divide `n` to an odd power,
`n = p^(2t+1) n₀` with `p ∤ n₀`, and let 3 not be a square modulo `p` (stated as: `p ∣ 3a² − b²` only if
`p ∣ a` and `p ∣ b`).  Let `3S = n(n² − 1)`.  Then there are no two orthogonal integer vectors `G` and
`H` with three coordinates and squared lengths `n W²` and `S W²`, `W ≠ 0`. -/
theorem no_pair_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnsq3 : ∀ a b : ℤ, (p : ℤ) ∣ 3 * (a * a) - b * b → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)
    {n n₀ S : ℤ} {t : ℕ} (hn : n = (p : ℤ) ^ (2 * t + 1) * n₀) (hn0 : ¬ (p : ℤ) ∣ n₀)
    (h3S : 3 * S = n * (n * n - 1))
    (G0 G1 G2 H0 H1 H2 W : ℤ) (hW : W ≠ 0)
    (hG : G0 * G0 + G1 * G1 + G2 * G2 = n * (W * W))
    (hH : H0 * H0 + H1 * H1 + H2 * H2 = S * (W * W))
    (hGH : G0 * H0 + G1 * H1 + G2 * H2 = 0) : False := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpn : (p : ℤ) ∣ n := ⟨(p : ℤ) ^ (2 * t) * n₀, by rw [hn]; ring⟩
  have hn₀0 : n₀ ≠ 0 := by rintro rfl; exact hn0 (dvd_zero _)
  have hnne : n ≠ 0 := by rw [hn]; exact mul_ne_zero (pow_ne_zero _ hp0) hn₀0
  have hn1 : ¬ (p : ℤ) ∣ n * n - 1 := by
    intro hd
    have h1 : (p : ℤ) ∣ 1 := by
      have h := dvd_sub (Dvd.dvd.mul_right hpn n) hd
      have e : n * n - (n * n - 1) = 1 := by ring
      rwa [e] at h
    have := Int.le_of_dvd (by norm_num) h1
    omega
  have h3 : ¬ (p : ℤ) ∣ 3 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  have hS0 : S ≠ 0 := by
    intro h0
    have h1 : n * n - 1 ≠ 0 := by intro h; exact hn1 (by rw [h]; exact dvd_zero _)
    have h2 := mul_ne_zero hnne h1
    rw [h0] at h3S
    exact h2 (by linarith)
  -- the vector product of `G` and `H` is not zero
  have hC : (G1 * H2 - G2 * H1) * (G1 * H2 - G2 * H1) + (G2 * H0 - G0 * H2) * (G2 * H0 - G0 * H2)
      + (G0 * H1 - G1 * H0) * (G0 * H1 - G1 * H0) = n * S * ((W * W) * (W * W)) := by
    linear_combination (H0 * H0 + H1 * H1 + H2 * H2) * hG + n * (W * W) * hH
      - (G0 * H0 + G1 * H1 + G2 * H2) * hGH
  have hCne : G1 * H2 - G2 * H1 ≠ 0 ∨ G2 * H0 - G0 * H2 ≠ 0 ∨ G0 * H1 - G1 * H0 ≠ 0 := by
    by_cases c0 : G1 * H2 - G2 * H1 = 0
    · by_cases c1 : G2 * H0 - G0 * H2 = 0
      · by_cases c2 : G0 * H1 - G1 * H0 = 0
        · exfalso
          rw [c0, c1, c2] at hC
          have h1 : n * S * ((W * W) * (W * W)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero hnne hS0) (mul_ne_zero (mul_ne_zero hW hW) (mul_ne_zero hW hW))
          exact h1 (by rw [← hC]; ring)
        · exact Or.inr (Or.inr c2)
      · exact Or.inr (Or.inl c1)
    · exact Or.inl c0
  obtain ⟨e, a, b, c, hC0, hC1, hC2, hprim⟩ := exists_primitive hp _ _ _ _ rfl hCne
  obtain ⟨v0, v1, v2, hv, hvn⟩ := three_vectors hp (by omega) hprim
  have hvC : v0 * (G1 * H2 - G2 * H1) + v1 * (G2 * H0 - G0 * H2) + v2 * (G0 * H1 - G1 * H0) = 0 := by
    rw [hC0, hC1, hC2]
    linear_combination (p : ℤ) ^ e * hv
  have hP := plane_identity G0 G1 G2 H0 H1 H2 v0 v1 v2 _ _ hG hH hGH hvC
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = v0 * v0 + v1 * v1 + v2 * v2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = v0 * G0 + v1 * G1 + v2 * G2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = v0 * H0 + v1 * H1 + v2 * H2 := ⟨_, rfl⟩
  rw [← hQ, ← hX, ← hY] at hP
  rw [← hQ] at hvn
  have hP2 : Q * n * S * (W * W) = X ^ 2 * S + Y ^ 2 * n := by
    apply mul_left_cancel₀ (mul_ne_zero hW hW)
    linear_combination hP
  have hP3 : 3 * (Q * S * (W * W)) = (n * n - 1) * X ^ 2 + 3 * Y ^ 2 := by
    apply mul_left_cancel₀ hnne
    linear_combination 3 * hP2 + X ^ 2 * h3S
  have hL : (3 * Y) * (3 * Y) - (-(3 * (n * n - 1))) * (X * X)
      = (p : ℤ) ^ (2 * t + 1) * (3 * n₀ * (n * n - 1) * Q) * (W * W) := by
    linear_combination (-3 : ℤ) * hP3 + (3 * Q * (W * W)) * h3S
      + (3 * Q * (W * W) * (n * n - 1)) * hn
  have hu : ∀ a b : ℤ, (p : ℤ) ∣ a * a - (-(3 * (n * n - 1))) * (b * b) →
      (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
    intro a b hab
    have h' : (p : ℤ) ∣ 3 * (b * b) - a * a := by
      obtain ⟨k1, hk1⟩ := hab
      obtain ⟨k2, hk2⟩ := hpn
      exact ⟨3 * k2 * n * (b * b) - k1, by linear_combination (3 * n * (b * b)) * hk2 - hk1⟩
    exact (hnsq3 b a h').symm
  have hK : ¬ (p : ℤ) ∣ 3 * n₀ * (n * n - 1) * Q := by
    intro hd
    rcases hprime.dvd_or_dvd hd with hd | hd
    · rcases hprime.dvd_or_dvd hd with hd | hd
      · rcases hprime.dvd_or_dvd hd with hd | hd
        · exact h3 hd
        · exact hn0 hd
      · exact hn1 hd
    · exact hvn hd
  have hne : 3 * Y ≠ 0 ∨ X ≠ 0 := by
    by_contra hcon
    have hY0 : 3 * Y = 0 := by
      by_contra h; exact hcon (Or.inl h)
    have hX0 : X = 0 := by
      by_contra h; exact hcon (Or.inr h)
    rw [hY0, hX0] at hL
    have hKne : 3 * n₀ * (n * n - 1) * Q ≠ 0 := by
      intro h; exact hK (by rw [h]; exact dvd_zero _)
    have h1 := mul_ne_zero (mul_ne_zero (pow_ne_zero (2 * t + 1) hp0) hKne) (mul_ne_zero hW hW)
    exact h1 (by rw [← hL]; ring)
  obtain ⟨m1, hm1, hm1'⟩ := parity_test hp hu _ (3 * Y) X rfl hne
  obtain ⟨m2, hm2, hm2'⟩ := sq_even_val hp hW
  exact odd_even_clash hp hm1 hm1' hm2 hm2' hK hL

end OLH
