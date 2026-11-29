import OLH_upper

/-!
# Lagrange's four-square theorem

Every natural number is a sum of four integer squares.  The proof is the classical one:
Euler's identity, a pigeonhole argument that gives a multiple `m p` of each prime `p` with
`0 < m < p` that is a sum of four squares, and descent on `m`.

"`p` is prime" is written out as `1 < p` and `∀ q, 1 < q → q < p → ¬ q ∣ p`.
-/

namespace OLH

/-- `n` is a sum of four integer squares. -/
def Sum4 (n : Int) : Prop := ∃ a b c d : Int, a * a + b * b + c * c + d * d = n

/-- Euler's four-square identity. -/
theorem euler4 (a b c d w x y z : Int) :
    (a*a + b*b + c*c + d*d) * (w*w + x*x + y*y + z*z)
      = (a*w + b*x + c*y + d*z) * (a*w + b*x + c*y + d*z)
      + (a*x - b*w + c*z - d*y) * (a*x - b*w + c*z - d*y)
      + (a*y - b*z - c*w + d*x) * (a*y - b*z - c*w + d*x)
      + (a*z + b*y - c*x - d*w) * (a*z + b*y - c*x - d*w) := by grind

theorem sum4_mul {m n : Int} (hm : Sum4 m) (hn : Sum4 n) : Sum4 (m * n) := by
  obtain ⟨a, b, c, d, rfl⟩ := hm
  obtain ⟨w, x, y, z, rfl⟩ := hn
  exact ⟨_, _, _, _, (euler4 a b c d w x y z).symm⟩

/-- A residue of `v` modulo `m` in the interval `(-m/2, m/2]`. -/
theorem sres (v m : Int) (hm : 0 < m) :
    ∃ v' k : Int, v = v' + k * m ∧ -m < 2 * v' ∧ 2 * v' ≤ m := by
  have h0 := Int.emod_nonneg v (by omega : m ≠ 0)
  have h1 := Int.emod_lt_of_pos v hm
  have h2 := Int.emod_add_mul_ediv v m
  by_cases h : 2 * (v % m) ≤ m
  · exact ⟨v % m, v / m, by rw [Int.mul_comm (v / m) m]; omega, by omega, h⟩
  · refine ⟨v % m - m, v / m + 1, ?_, by omega, by omega⟩
    have : (v / m + 1) * m = m * (v / m) + m := by grind
    omega

theorem sq_le_sq' (u m : Int) (h1 : -m ≤ u) (h2 : u ≤ m) : u * u ≤ m * m := by
  have := Int.mul_nonneg (by omega : 0 ≤ m - u) (by omega : 0 ≤ m + u)
  have e : (m - u) * (m + u) = m * m - u * u := by grind
  omega

theorem sq_eq_zero' (a : Int) (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

/-- **Descent.** If `m p` is a sum of four squares with `1 < m < p` and `p` prime, then so is
`m' p` for some `0 < m' < m`. -/
theorem descent (p m : Nat) (hm1 : 1 < m) (hmp : m < p)
    (hp : ∀ q, 1 < q → q < p → ¬ q ∣ p)
    (h : Sum4 ((m : Int) * (p : Int))) :
    ∃ m' : Nat, 0 < m' ∧ m' < m ∧ Sum4 ((m' : Int) * (p : Int)) := by
  obtain ⟨a, b, c, d, H⟩ := h
  have hndvd : ¬ ((m : Int) ∣ (p : Int)) := fun hd => hp m hm1 hmp (Int.natCast_dvd_natCast.mp hd)
  have hM0 : (0 : Int) < m := by omega
  generalize hMg : (m : Int) = M at *
  generalize (p : Int) = P at *
  obtain ⟨a', ka, rfl, ha1, ha2⟩ := sres a M hM0
  obtain ⟨b', kb, rfl, hb1, hb2⟩ := sres b M hM0
  obtain ⟨c', kc, rfl, hc1, hc2⟩ := sres c M hM0
  obtain ⟨d', kd, rfl, hd1, hd2⟩ := sres d M hM0
  -- the sum of the squares of the residues is `M r`
  have I1 : (a' + ka * M) * (a' + ka * M) + (b' + kb * M) * (b' + kb * M)
        + (c' + kc * M) * (c' + kc * M) + (d' + kd * M) * (d' + kd * M)
      = (a' * a' + b' * b' + c' * c' + d' * d')
        + M * (2 * a' * ka + ka * ka * M + 2 * b' * kb + kb * kb * M
              + 2 * c' * kc + kc * kc * M + 2 * d' * kd + kd * kd * M) := by grind
  rw [H] at I1
  generalize hU : 2 * a' * ka + ka * ka * M + 2 * b' * kb + kb * kb * M
              + 2 * c' * kc + kc * kc * M + 2 * d' * kd + kd * kd * M = U at I1
  have hT : a' * a' + b' * b' + c' * c' + d' * d' = M * (P - U) := by
    have : M * (P - U) = M * P - M * U := by grind
    omega
  -- bounds on r = P - U
  have na := mul_self_nonneg' a'
  have nb := mul_self_nonneg' b'
  have nc := mul_self_nonneg' c'
  have nd := mul_self_nonneg' d'
  have ba := sq_le_sq' (2 * a') M (by omega) ha2
  have bb := sq_le_sq' (2 * b') M (by omega) hb2
  have bc := sq_le_sq' (2 * c') M (by omega) hc2
  have bd := sq_le_sq' (2 * d') M (by omega) hd2
  have e4 : ∀ t : Int, (2 * t) * (2 * t) = 4 * (t * t) := by intro t; grind
  rw [e4] at ba bb bc bd
  have hr0 : 0 ≤ P - U := by
    apply Int.le_of_not_gt
    intro hneg
    have := Int.mul_neg_of_pos_of_neg hM0 hneg
    omega
  have hrM : P - U ≤ M := by
    apply Int.le_of_mul_le_mul_left (a := M) _ hM0
    omega
  have hr_ne0 : P - U ≠ 0 := by
    intro h0
    rw [h0] at hT
    have hz : a' * a' + b' * b' + c' * c' + d' * d' = 0 := by rw [hT]; simp
    have a0 := sq_eq_zero' a' (by omega)
    have b0 := sq_eq_zero' b' (by omega)
    have c0 := sq_eq_zero' c' (by omega)
    have d0 := sq_eq_zero' d' (by omega)
    subst a0 b0 c0 d0
    apply hndvd
    refine ⟨ka * ka + kb * kb + kc * kc + kd * kd, ?_⟩
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hM0)
    rw [← H]; grind
  have hr_neM : P - U ≠ M := by
    intro hM
    rw [hM] at hT
    have a2 : (2 * a' - M) * (2 * a' + M) = 0 := by
      have : (2 * a' - M) * (2 * a' + M) = 4 * (a' * a') - M * M := by grind
      omega
    have b2 : (2 * b' - M) * (2 * b' + M) = 0 := by
      have : (2 * b' - M) * (2 * b' + M) = 4 * (b' * b') - M * M := by grind
      omega
    have c2 : (2 * c' - M) * (2 * c' + M) = 0 := by
      have : (2 * c' - M) * (2 * c' + M) = 4 * (c' * c') - M * M := by grind
      omega
    have d2 : (2 * d' - M) * (2 * d' + M) = 0 := by
      have : (2 * d' - M) * (2 * d' + M) = 4 * (d' * d') - M * M := by grind
      omega
    have a3 : M = 2 * a' := by rcases Int.mul_eq_zero.mp a2 with h | h <;> omega
    have b3 : a' = b' := by rcases Int.mul_eq_zero.mp b2 with h | h <;> omega
    have c3 : a' = c' := by rcases Int.mul_eq_zero.mp c2 with h | h <;> omega
    have d3 : a' = d' := by rcases Int.mul_eq_zero.mp d2 with h | h <;> omega
    subst b3 c3 d3 a3
    apply hndvd
    refine ⟨1 + ka * ka + ka + kb * kb + kb + kc * kc + kc + kd * kd + kd, ?_⟩
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hM0)
    rw [← H]; grind
  -- Euler's identity with the residues
  have E := euler4 (a' + ka * M) (b' + kb * M) (c' + kc * M) (d' + kd * M) a' b' c' d'
  have z0 : (a' + ka * M) * a' + (b' + kb * M) * b' + (c' + kc * M) * c' + (d' + kd * M) * d'
      = M * (P - ((a' + ka * M) * ka + (b' + kb * M) * kb + (c' + kc * M) * kc + (d' + kd * M) * kd)) := by
    rw [show M * (P - ((a' + ka * M) * ka + (b' + kb * M) * kb + (c' + kc * M) * kc + (d' + kd * M) * kd))
          = M * P - M * ((a' + ka * M) * ka + (b' + kb * M) * kb + (c' + kc * M) * kc + (d' + kd * M) * kd)
        by grind, ← H]
    grind
  have z1 : (a' + ka * M) * b' - (b' + kb * M) * a' + (c' + kc * M) * d' - (d' + kd * M) * c'
      = M * (ka * b' - kb * a' + kc * d' - kd * c') := by grind
  have z2 : (a' + ka * M) * c' - (b' + kb * M) * d' - (c' + kc * M) * a' + (d' + kd * M) * b'
      = M * (ka * c' - kb * d' - kc * a' + kd * b') := by grind
  have z3 : (a' + ka * M) * d' + (b' + kb * M) * c' - (c' + kc * M) * b' - (d' + kd * M) * a'
      = M * (ka * d' + kb * c' - kc * b' - kd * a') := by grind
  rw [H, hT, z0, z1, z2, z3] at E
  generalize P - ((a' + ka * M) * ka + (b' + kb * M) * kb + (c' + kc * M) * kc + (d' + kd * M) * kd) = w0 at E
  generalize ka * b' - kb * a' + kc * d' - kd * c' = w1 at E
  generalize ka * c' - kb * d' - kc * a' + kd * b' = w2 at E
  generalize ka * d' + kb * c' - kc * b' - kd * a' = w3 at E
  refine ⟨(P - U).toNat, by omega, by omega, w0, w1, w2, w3, ?_⟩
  rw [Int.toNat_of_nonneg hr0]
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (Int.ne_of_gt hM0) (Int.ne_of_gt hM0))
  rw [show M * M * ((P - U) * P) = M * P * (M * (P - U)) by grind, E]
  grind

/-- Pigeonhole: `N + 1` values below `N` cannot all be different. -/
theorem pigeon : ∀ (N : Nat) (f : Nat → Nat), (∀ i, i ≤ N → f i < N) →
    ∃ i j, i < j ∧ j ≤ N ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | N + 1, f, h => by
    by_cases hc : ∃ i, i ≤ N ∧ f i = f (N + 1)
    · obtain ⟨i, hi, e⟩ := hc
      exact ⟨i, N + 1, by omega, Nat.le_refl _, e⟩
    · have hne : ∀ i, i ≤ N → f i ≠ f (N + 1) := fun i hi e => hc ⟨i, hi, e⟩
      have hv := h (N + 1) (Nat.le_refl _)
      obtain ⟨i, j, hij, hj, e⟩ := pigeon N (fun i => if f i < f (N + 1) then f i else f i - 1)
        (by
          intro i hi
          have h1 := h i (by omega)
          have h2 := hne i hi
          show (if f i < f (N + 1) then f i else f i - 1) < N
          split <;> omega)
      have h1 := hne i (by omega)
      have h2 := hne j hj
      refine ⟨i, j, hij, by omega, ?_⟩
      split at e <;> split at e <;> omega

/-- Euclid's lemma for a prime `p`. -/
theorem prime_dvd_mul (p : Nat) (hp1 : 1 < p) (hp : ∀ q, 1 < q → q < p → ¬ q ∣ p)
    (a b : Nat) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg : Nat.gcd p a = 1 := by
      have d1 : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have d2 : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd (by omega) d1
      have hpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by omega)
      by_cases h1 : Nat.gcd p a = 1
      · exact h1
      · by_cases h2 : Nat.gcd p a = p
        · rw [h2] at d2; exact absurd d2 ha
        · exact absurd d1 (hp _ (by omega) (by omega))
    exact Nat.Coprime.dvd_of_dvd_mul_left hg h

/-- The squares of `0, …, h` are different modulo the prime `p = 2h + 1`. -/
theorem sq_inj_mod (p h : Nat) (hph : p = 2 * h + 1) (hp1 : 1 < p)
    (hp : ∀ q, 1 < q → q < p → ¬ q ∣ p) (i j : Nat) (hij : i < j) (hj : j ≤ h)
    (e : (i * i) % p = (j * j) % p) : False := by
  have d : p ∣ j * j - i * i := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
  rw [Nat.mul_self_sub_mul_self_eq] at d
  rcases prime_dvd_mul p hp1 hp _ _ d with d1 | d1
  · have := Nat.le_of_dvd (by omega) d1; omega
  · have := Nat.le_of_dvd (by omega) d1; omega

/-- For every prime `p` some multiple `m p` with `0 < m < p` is a sum of four squares. -/
theorem stepA (p : Nat) (hp1 : 1 < p) (hp : ∀ q, 1 < q → q < p → ¬ q ∣ p) :
    ∃ m : Nat, 0 < m ∧ m < p ∧ Sum4 ((m : Int) * (p : Int)) := by
  by_cases h2 : p = 2
  · subst h2; exact ⟨1, by decide, by decide, 1, 1, 0, 0, by decide⟩
  · have hodd : p % 2 = 1 := by
      by_cases h : p % 2 = 1
      · exact h
      · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) (hp 2 (by decide) (by omega))
    obtain ⟨h, hph⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
    obtain ⟨i, j, hij, hj, e⟩ := pigeon p
      (fun i => if i ≤ h then (i * i) % p else p - 1 - ((i - h - 1) * (i - h - 1)) % p)
      (by
        intro i hi
        show (if i ≤ h then (i * i) % p else p - 1 - ((i - h - 1) * (i - h - 1)) % p) < p
        split
        · exact Nat.mod_lt _ (by omega)
        · omega)
    by_cases hi : i ≤ h
    · by_cases hj' : j ≤ h
      · rw [if_pos hi, if_pos hj'] at e
        exact (sq_inj_mod p h hph hp1 hp i j hij hj' e).elim
      · rw [if_pos hi, if_neg hj'] at e
        have hy : j - h - 1 ≤ h := by omega
        generalize j - h - 1 = y at e hy
        have hB := Nat.mod_lt (y * y) (by omega : 0 < p)
        have ea := Nat.div_add_mod (i * i) p
        have eb := Nat.div_add_mod (y * y) p
        have hmp : i * i + y * y + 1 = ((i * i) / p + (y * y) / p + 1) * p := by
          have : ((i * i) / p + (y * y) / p + 1) * p = p * ((i * i) / p) + p * ((y * y) / p) + p := by
            grind
          omega
        have hii : i * i ≤ h * h := Nat.mul_le_mul hi hi
        have hyy : y * y ≤ h * h := Nat.mul_le_mul hy hy
        have epp : p * p = 4 * (h * h) + 4 * h + 1 := by subst hph; grind
        refine ⟨(i * i) / p + (y * y) / p + 1, Nat.succ_pos _, ?_, (i : Int), (y : Int), 1, 0, ?_⟩
        · apply Nat.lt_of_mul_lt_mul_right (a := p)
          omega
        · have := congrArg (fun t : Nat => (t : Int)) hmp
          simp only [Int.natCast_add, Int.natCast_mul] at this
          rw [Int.natCast_add, Int.natCast_add]
          omega
    · have hj' : ¬ j ≤ h := by omega
      rw [if_neg hi, if_neg hj'] at e
      have h1 := Nat.mod_lt ((i - h - 1) * (i - h - 1)) (by omega : 0 < p)
      have h3 := Nat.mod_lt ((j - h - 1) * (j - h - 1)) (by omega : 0 < p)
      exact (sq_inj_mod p h hph hp1 hp (i - h - 1) (j - h - 1) (by omega) (by omega) (by omega)).elim

/-- Every prime is a sum of four squares. -/
theorem prime_sum4 (p : Nat) (hp1 : 1 < p) (hp : ∀ q, 1 < q → q < p → ¬ q ∣ p) :
    Sum4 (p : Int) := by
  obtain ⟨m, hm0, hmp, hs⟩ := stepA p hp1 hp
  have loop : ∀ k m : Nat, m ≤ k → 0 < m → m < p → Sum4 ((m : Int) * (p : Int)) → Sum4 (p : Int) := by
    intro k
    induction k with
    | zero => intro m h1 h2; omega
    | succ k ih =>
      intro m hle h0 hlt hs
      by_cases h1 : m = 1
      · subst h1; simpa using hs
      · obtain ⟨m', h0', hlt', hs'⟩ := descent p m (by omega) hlt hp hs
        exact ih m' (by omega) h0' (by omega) hs'
  exact loop m m (Nat.le_refl _) hm0 hmp hs

/-- **Lagrange's four-square theorem.** -/
theorem four_squares (n : Nat) : Sum4 (n : Int) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; exact ⟨0, 0, 0, 0, by decide⟩
    by_cases h1 : n = 1
    · subst h1; exact ⟨1, 0, 0, 0, by decide⟩
    by_cases hc : ∃ q, 1 < q ∧ q < n ∧ q ∣ n
    · obtain ⟨q, hq1, hqn, ⟨r, rfl⟩⟩ := hc
      have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => h0 (by rw [h]; simp))
      have hr : r < q * r := (Nat.lt_mul_iff_one_lt_left hr0).mpr hq1
      have := sum4_mul (ih q hqn) (ih r hr)
      rw [Int.natCast_mul]; exact this
    · exact prime_sum4 n (by omega) (fun q h1 h2 h3 => hc ⟨q, h1, h2, h3⟩)

#print axioms four_squares

end OLH
