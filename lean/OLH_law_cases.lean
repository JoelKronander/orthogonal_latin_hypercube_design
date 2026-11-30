import OLH_law
import FourSq
import OLH_many

/-!
# Consequences of the arithmetic law

* `no_sol`: if `p` is a prime with `p ≡ 3 (mod 4)` that does not divide `K`, then
  `x² + y² = p K z²` has only the solution `z = 0` (infinite descent).  The two properties of
  `p` that the descent uses are finite checks, done by `decide` for each prime needed.
* `two_squares_of_four_dvd`: the law for every multiple of 4, using Lagrange's four-square
  theorem (`FourSq.lean`).
* `no_olh_of_prime`: a design with `n - 2` columns is impossible when such a prime divides
  `3 (n² - 1)` exactly once.  `no_olh_of_twelve_dvd`: no multiple of 12 has one.
* `no_olh_<n>`: for each of the 79 multiples of 4 up to 400 that fail the test, no design with
  `n - 2` columns exists.
-/

namespace OLH

/-! ## Infinite descent -/

theorem good_mul (p : Nat) (hp : 0 < p)
    (g : ∀ r, r < p → ∀ s, s < p → (r * s) % p = 0 → r = 0 ∨ s = 0)
    (a b : Int) (h : (a * b) % (p : Int) = 0) : a % (p : Int) = 0 ∨ b % (p : Int) = 0 := by
  have hp' : (0 : Int) < p := by omega
  have hpn : (p : Int) ≠ 0 := by omega
  have ha0 := Int.emod_nonneg a hpn
  have ha1 := Int.emod_lt_of_pos a hp'
  have hb0 := Int.emod_nonneg b hpn
  have hb1 := Int.emod_lt_of_pos b hp'
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le ha0
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hb0
  rw [Int.mul_emod, hr, hs] at h
  have h' : (r * s) % p = 0 := by
    have : ((r * s % p : Nat) : Int) = 0 := by rw [Int.natCast_emod, Int.natCast_mul]; exact h
    exact Int.natCast_eq_zero.mp this
  rcases g r (by omega) s (by omega) h' with h | h
  · left; rw [hr, h]; rfl
  · right; rw [hs, h]; rfl

theorem good_sq (p : Nat) (hp : 0 < p)
    (g : ∀ r, r < p → ∀ s, s < p → (r * r + s * s) % p = 0 → r = 0 ∧ s = 0)
    (a b : Int) (h : (a * a + b * b) % (p : Int) = 0) : a % (p : Int) = 0 ∧ b % (p : Int) = 0 := by
  have hp' : (0 : Int) < p := by omega
  have hpn : (p : Int) ≠ 0 := by omega
  have ha0 := Int.emod_nonneg a hpn
  have ha1 := Int.emod_lt_of_pos a hp'
  have hb0 := Int.emod_nonneg b hpn
  have hb1 := Int.emod_lt_of_pos b hp'
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le ha0
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hb0
  rw [Int.add_emod, Int.mul_emod a, Int.mul_emod b, hr, hs, ← Int.add_emod] at h
  have h' : (r * r + s * s) % p = 0 := by
    have : ((((r * r + s * s) % p : Nat)) : Int) = 0 := by
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; exact h
    exact Int.natCast_eq_zero.mp this
  obtain ⟨h1, h2⟩ := g r (by omega) s (by omega) h'
  exact ⟨by rw [hr, h1]; rfl, by rw [hs, h2]; rfl⟩

/-- If `p²` divides the right-hand side, it can be removed. -/
theorem strip_sq (p : Nat) (hp : 1 < p)
    (g2 : ∀ a b : Int, (a * a + b * b) % (p : Int) = 0 → a % (p : Int) = 0 ∧ b % (p : Int) = 0)
    (K x y z : Int) (h : x * x + y * y = (p : Int) * (p : Int) * K * (z * z)) :
    ∃ x' y' : Int, x' * x' + y' * y' = K * (z * z) := by
  have h0 : (x * x + y * y) % (p : Int) = 0 := by
    rw [h, Int.mul_assoc, Int.mul_assoc]; exact Int.mul_emod_right _ _
  obtain ⟨hx, hy⟩ := g2 x y h0
  obtain ⟨x', rfl⟩ := Int.dvd_of_emod_eq_zero hx
  obtain ⟨y', rfl⟩ := Int.dvd_of_emod_eq_zero hy
  have hp0 : (p : Int) * (p : Int) ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
  exact ⟨x', y', Int.eq_of_mul_eq_mul_left hp0 (by grind)⟩

/-- **Descent.** If `p` divides a sum of two squares only when it divides both, and `p ∤ K`,
then `x² + y² = p K z²` forces `z = 0`. -/
theorem no_sol (p : Nat) (hp : 1 < p)
    (g1 : ∀ a b : Int, (a * b) % (p : Int) = 0 → a % (p : Int) = 0 ∨ b % (p : Int) = 0)
    (g2 : ∀ a b : Int, (a * a + b * b) % (p : Int) = 0 → a % (p : Int) = 0 ∧ b % (p : Int) = 0)
    (K : Int) (hK : K % (p : Int) ≠ 0) :
    ∀ (m : Nat) (x y z : Int), z.natAbs ≤ m → x * x + y * y = (p : Int) * K * (z * z) → z = 0
  | 0, x, y, z, hz, _ => by omega
  | m + 1, x, y, z, hz, h => by
    have hp0 : (p : Int) ≠ 0 := by omega
    have h0 : (x * x + y * y) % (p : Int) = 0 := by
      rw [h, Int.mul_assoc]; exact Int.mul_emod_right _ _
    obtain ⟨hx, hy⟩ := g2 x y h0
    obtain ⟨x', rfl⟩ := Int.dvd_of_emod_eq_zero hx
    obtain ⟨y', rfl⟩ := Int.dvd_of_emod_eq_zero hy
    have h1 : (p : Int) * (x' * x' + y' * y') = K * (z * z) :=
      Int.eq_of_mul_eq_mul_left hp0 (by grind)
    have h2 : (K * (z * z)) % (p : Int) = 0 := by rw [← h1]; exact Int.mul_emod_right _ _
    rcases g1 _ _ h2 with hk | hzz
    · exact absurd hk hK
    · have hz' : z % (p : Int) = 0 := by rcases g1 _ _ hzz with h | h <;> exact h
      obtain ⟨z', rfl⟩ := Int.dvd_of_emod_eq_zero hz'
      have h3 : x' * x' + y' * y' = (p : Int) * K * (z' * z') :=
        Int.eq_of_mul_eq_mul_left hp0 (by grind)
      have hz'' : z'.natAbs ≤ m := by
        rw [Int.natAbs_mul] at hz
        have hp2 : 2 ≤ (p : Int).natAbs := by omega
        have : 2 * z'.natAbs ≤ (p : Int).natAbs * z'.natAbs := Nat.mul_le_mul_right _ hp2
        omega
      rw [no_sol p hp g1 g2 K hK m x' y' z' hz'' h3]; simp

/-! ## The primes that are needed -/


theorem g1_3 : ∀ a b : Int, (a * b) % (((3 : Nat)) : Int) = 0 → a % (((3 : Nat)) : Int) = 0 ∨ b % (((3 : Nat)) : Int) = 0 :=
  good_mul 3 (by decide) (by decide +kernel)

theorem g2_3 : ∀ a b : Int, (a * a + b * b) % (((3 : Nat)) : Int) = 0 → a % (((3 : Nat)) : Int) = 0 ∧ b % (((3 : Nat)) : Int) = 0 :=
  good_sq 3 (by decide) (by decide +kernel)

theorem g1_7 : ∀ a b : Int, (a * b) % (((7 : Nat)) : Int) = 0 → a % (((7 : Nat)) : Int) = 0 ∨ b % (((7 : Nat)) : Int) = 0 :=
  good_mul 7 (by decide) (by decide +kernel)

theorem g2_7 : ∀ a b : Int, (a * a + b * b) % (((7 : Nat)) : Int) = 0 → a % (((7 : Nat)) : Int) = 0 ∧ b % (((7 : Nat)) : Int) = 0 :=
  good_sq 7 (by decide) (by decide +kernel)

theorem g1_11 : ∀ a b : Int, (a * b) % (((11 : Nat)) : Int) = 0 → a % (((11 : Nat)) : Int) = 0 ∨ b % (((11 : Nat)) : Int) = 0 :=
  good_mul 11 (by decide) (by decide +kernel)

theorem g2_11 : ∀ a b : Int, (a * a + b * b) % (((11 : Nat)) : Int) = 0 → a % (((11 : Nat)) : Int) = 0 ∧ b % (((11 : Nat)) : Int) = 0 :=
  good_sq 11 (by decide) (by decide +kernel)

theorem g1_19 : ∀ a b : Int, (a * b) % (((19 : Nat)) : Int) = 0 → a % (((19 : Nat)) : Int) = 0 ∨ b % (((19 : Nat)) : Int) = 0 :=
  good_mul 19 (by decide) (by decide +kernel)

theorem g2_19 : ∀ a b : Int, (a * a + b * b) % (((19 : Nat)) : Int) = 0 → a % (((19 : Nat)) : Int) = 0 ∧ b % (((19 : Nat)) : Int) = 0 :=
  good_sq 19 (by decide) (by decide +kernel)

theorem g1_23 : ∀ a b : Int, (a * b) % (((23 : Nat)) : Int) = 0 → a % (((23 : Nat)) : Int) = 0 ∨ b % (((23 : Nat)) : Int) = 0 :=
  good_mul 23 (by decide) (by decide +kernel)

theorem g2_23 : ∀ a b : Int, (a * a + b * b) % (((23 : Nat)) : Int) = 0 → a % (((23 : Nat)) : Int) = 0 ∧ b % (((23 : Nat)) : Int) = 0 :=
  good_sq 23 (by decide) (by decide +kernel)

theorem g1_43 : ∀ a b : Int, (a * b) % (((43 : Nat)) : Int) = 0 → a % (((43 : Nat)) : Int) = 0 ∨ b % (((43 : Nat)) : Int) = 0 :=
  good_mul 43 (by decide) (by decide +kernel)

theorem g2_43 : ∀ a b : Int, (a * a + b * b) % (((43 : Nat)) : Int) = 0 → a % (((43 : Nat)) : Int) = 0 ∧ b % (((43 : Nat)) : Int) = 0 :=
  good_sq 43 (by decide) (by decide +kernel)

theorem g1_47 : ∀ a b : Int, (a * b) % (((47 : Nat)) : Int) = 0 → a % (((47 : Nat)) : Int) = 0 ∨ b % (((47 : Nat)) : Int) = 0 :=
  good_mul 47 (by decide) (by decide +kernel)

theorem g2_47 : ∀ a b : Int, (a * a + b * b) % (((47 : Nat)) : Int) = 0 → a % (((47 : Nat)) : Int) = 0 ∧ b % (((47 : Nat)) : Int) = 0 :=
  good_sq 47 (by decide) (by decide +kernel)

theorem g1_67 : ∀ a b : Int, (a * b) % (((67 : Nat)) : Int) = 0 → a % (((67 : Nat)) : Int) = 0 ∨ b % (((67 : Nat)) : Int) = 0 :=
  good_mul 67 (by decide) (by decide +kernel)

theorem g2_67 : ∀ a b : Int, (a * a + b * b) % (((67 : Nat)) : Int) = 0 → a % (((67 : Nat)) : Int) = 0 ∧ b % (((67 : Nat)) : Int) = 0 :=
  good_sq 67 (by decide) (by decide +kernel)

theorem g1_71 : ∀ a b : Int, (a * b) % (((71 : Nat)) : Int) = 0 → a % (((71 : Nat)) : Int) = 0 ∨ b % (((71 : Nat)) : Int) = 0 :=
  good_mul 71 (by decide) (by decide +kernel)

theorem g2_71 : ∀ a b : Int, (a * a + b * b) % (((71 : Nat)) : Int) = 0 → a % (((71 : Nat)) : Int) = 0 ∧ b % (((71 : Nat)) : Int) = 0 :=
  good_sq 71 (by decide) (by decide +kernel)

theorem g1_103 : ∀ a b : Int, (a * b) % (((103 : Nat)) : Int) = 0 → a % (((103 : Nat)) : Int) = 0 ∨ b % (((103 : Nat)) : Int) = 0 :=
  good_mul 103 (by decide) (by decide +kernel)

theorem g2_103 : ∀ a b : Int, (a * a + b * b) % (((103 : Nat)) : Int) = 0 → a % (((103 : Nat)) : Int) = 0 ∧ b % (((103 : Nat)) : Int) = 0 :=
  good_sq 103 (by decide) (by decide +kernel)

theorem g1_127 : ∀ a b : Int, (a * b) % (((127 : Nat)) : Int) = 0 → a % (((127 : Nat)) : Int) = 0 ∨ b % (((127 : Nat)) : Int) = 0 :=
  good_mul 127 (by decide) (by decide +kernel)

theorem g2_127 : ∀ a b : Int, (a * a + b * b) % (((127 : Nat)) : Int) = 0 → a % (((127 : Nat)) : Int) = 0 ∧ b % (((127 : Nat)) : Int) = 0 :=
  good_sq 127 (by decide) (by decide +kernel)


/-! ## Run sizes up to 400 that fail the test: no design with `n - 2` columns -/


theorem no_olh_8 : ¬ ∃ D : List (List Int), IsOLH 8 6 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 8 (by decide) (by decide) 12 4 2 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 7) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 7) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 7 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_12 : ¬ ∃ D : List (List Int), IsOLH 12 10 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 12 (by decide) (by decide) 23 5 3 3 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 143 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 143 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_20 : ¬ ∃ D : List (List Int), IsOLH 20 18 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 20 (by decide) (by decide) 51 7 3 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 171 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 171 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_24 : ¬ ∃ D : List (List Int), IsOLH 24 22 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 24 (by decide) (by decide) 66 12 10 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 575 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 575 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_32 : ¬ ∃ D : List (List Int), IsOLH 32 30 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 32 (by decide) (by decide) 104 8 4 4 (by decide +kernel) D h
  have e0 : x * x + y * y = ((11 : Nat) : Int) * 279 * (z * z) := by omega
  exact hz (no_sol 11 (by decide) g1_11 g2_11 279 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_36 : ¬ ∃ D : List (List Int), IsOLH 36 34 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 36 (by decide) (by decide) 124 12 4 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 1295 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 1295 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_44 : ¬ ∃ D : List (List Int), IsOLH 44 42 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 44 (by decide) (by decide) 167 21 7 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 215) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 215) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 215 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_48 : ¬ ∃ D : List (List Int), IsOLH 48 46 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 48 (by decide) (by decide) 190 26 6 6 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 2303 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 2303 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_56 : ¬ ∃ D : List (List Int), IsOLH 56 54 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 56 (by decide) (by decide) 240 30 4 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((11 : Nat) : Int) * 855 * (z * z) := by omega
  exact hz (no_sol 11 (by decide) g1_11 g2_11 855 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_60 : ¬ ∃ D : List (List Int), IsOLH 60 58 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 60 (by decide) (by decide) 267 23 9 9 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 3599 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 3599 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_64 : ¬ ∃ D : List (List Int), IsOLH 64 62 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 64 (by decide) (by decide) 292 44 12 4 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 455) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 455) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 455 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_68 : ¬ ∃ D : List (List Int), IsOLH 68 66 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 68 (by decide) (by decide) 323 21 3 3 (by decide +kernel) D h
  have e0 : x * x + y * y = ((23 : Nat) : Int) * 603 * (z * z) := by omega
  exact hz (no_sol 23 (by decide) g1_23 g2_23 603 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_72 : ¬ ∃ D : List (List Int), IsOLH 72 70 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 72 (by decide) (by decide) 352 22 2 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 5183 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 5183 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_76 : ¬ ∃ D : List (List Int), IsOLH 76 74 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 76 (by decide) (by decide) 382 18 6 4 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 2475 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 2475 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_80 : ¬ ∃ D : List (List Int), IsOLH 80 78 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 80 (by decide) (by decide) 412 24 16 8 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 79)) * (z * z) := by omega
  obtain ⟨x2, y2, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 79)) x y z e0
  obtain ⟨x1, y1, e2⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 79) x2 y2 z e1
  exact hz (no_sol 3 (by decide) g1_3 g2_3 79 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e2)

theorem no_olh_84 : ¬ ∃ D : List (List Int), IsOLH 84 82 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 84 (by decide) (by decide) 444 20 2 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 7055 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 7055 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_92 : ¬ ∃ D : List (List Int), IsOLH 92 90 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 92 (by decide) (by decide) 509 21 3 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 3627 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 3627 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_96 : ¬ ∃ D : List (List Int), IsOLH 96 94 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 96 (by decide) (by decide) 540 56 12 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 9215 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 9215 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_100 : ¬ ∃ D : List (List Int), IsOLH 100 98 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 100 (by decide) (by decide) 577 19 3 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 1111) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 1111) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 1111 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_104 : ¬ ∃ D : List (List Int), IsOLH 104 102 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 104 (by decide) (by decide) 612 18 6 4 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 4635 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 4635 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_108 : ¬ ∃ D : List (List Int), IsOLH 108 106 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 108 (by decide) (by decide) 647 35 5 3 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 11663 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 11663 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_116 : ¬ ∃ D : List (List Int), IsOLH 116 114 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 116 (by decide) (by decide) 721 19 7 3 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 1495) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 1495) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 1495 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_120 : ¬ ∃ D : List (List Int), IsOLH 120 118 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 120 (by decide) (by decide) 758 36 10 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 14399 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 14399 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_128 : ¬ ∃ D : List (List Int), IsOLH 128 126 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 128 (by decide) (by decide) 832 72 40 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((43 : Nat) : Int) * 1143 * (z * z) := by omega
  exact hz (no_sol 43 (by decide) g1_43 g2_43 1143 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_132 : ¬ ∃ D : List (List Int), IsOLH 132 130 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 132 (by decide) (by decide) 875 31 5 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 17423 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 17423 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_140 : ¬ ∃ D : List (List Int), IsOLH 140 138 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 140 (by decide) (by decide) 956 26 2 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((47 : Nat) : Int) * 1251 * (z * z) := by omega
  exact hz (no_sol 47 (by decide) g1_47 g2_47 1251 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_144 : ¬ ∃ D : List (List Int), IsOLH 144 142 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 144 (by decide) (by decide) 996 56 8 8 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 20735 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 20735 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_152 : ¬ ∃ D : List (List Int), IsOLH 152 150 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 152 (by decide) (by decide) 1080 58 28 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 2567) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 2567) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 2567 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_156 : ¬ ∃ D : List (List Int), IsOLH 156 154 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 156 (by decide) (by decide) 1123 59 27 9 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 24335 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 24335 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_160 : ¬ ∃ D : List (List Int), IsOLH 160 158 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 160 (by decide) (by decide) 1168 32 4 4 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 10971 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 10971 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_164 : ¬ ∃ D : List (List Int), IsOLH 164 162 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 164 (by decide) (by decide) 1212 36 4 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((11 : Nat) : Int) * 7335 * (z * z) := by omega
  exact hz (no_sol 11 (by decide) g1_11 g2_11 7335 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_168 : ¬ ∃ D : List (List Int), IsOLH 168 166 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 168 (by decide) (by decide) 1256 54 6 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 28223 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 28223 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_172 : ¬ ∃ D : List (List Int), IsOLH 172 170 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 172 (by decide) (by decide) 1302 28 10 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 3287) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 3287) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 3287 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_176 : ¬ ∃ D : List (List Int), IsOLH 176 174 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 176 (by decide) (by decide) 1348 8 4 4 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 13275 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 13275 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_180 : ¬ ∃ D : List (List Int), IsOLH 180 178 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 180 (by decide) (by decide) 1394 24 8 8 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 32399 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 32399 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_188 : ¬ ∃ D : List (List Int), IsOLH 188 186 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 188 (by decide) (by decide) 1488 26 2 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 15147 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 15147 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_192 : ¬ ∃ D : List (List Int), IsOLH 192 190 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 192 (by decide) (by decide) 1532 108 20 12 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 36863 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 36863 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_200 : ¬ ∃ D : List (List Int), IsOLH 200 198 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 200 (by decide) (by decide) 1632 56 6 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((67 : Nat) : Int) * 1791 * (z * z) := by omega
  exact hz (no_sol 67 (by decide) g1_67 g2_67 1791 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_204 : ¬ ∃ D : List (List Int), IsOLH 204 202 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 204 (by decide) (by decide) 1682 26 4 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 41615 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 41615 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_208 : ¬ ∃ D : List (List Int), IsOLH 208 206 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 208 (by decide) (by decide) 1730 78 22 10 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 4807) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 4807) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 4807 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_212 : ¬ ∃ D : List (List Int), IsOLH 212 210 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 212 (by decide) (by decide) 1781 61 17 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((71 : Nat) : Int) * 1899 * (z * z) := by omega
  exact hz (no_sol 71 (by decide) g1_71 g2_71 1899 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_216 : ¬ ∃ D : List (List Int), IsOLH 216 214 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 216 (by decide) (by decide) 1832 54 4 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 46655 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 46655 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_224 : ¬ ∃ D : List (List Int), IsOLH 224 222 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 224 (by decide) (by decide) 1932 116 16 8 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 5575) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 5575) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 5575 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_228 : ¬ ∃ D : List (List Int), IsOLH 228 226 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 228 (by decide) (by decide) 1987 45 17 15 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 51983 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 51983 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_232 : ¬ ∃ D : List (List Int), IsOLH 232 230 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 232 (by decide) (by decide) 2040 26 6 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 23067 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 23067 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_236 : ¬ ∃ D : List (List Int), IsOLH 236 234 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 236 (by decide) (by decide) 2093 23 9 9 (by decide +kernel) D h
  have e0 : x * x + y * y = ((47 : Nat) : Int) * 3555 * (z * z) := by omega
  exact hz (no_sol 47 (by decide) g1_47 g2_47 3555 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_240 : ¬ ∃ D : List (List Int), IsOLH 240 238 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 240 (by decide) (by decide) 2146 50 10 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 57599 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 57599 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_248 : ¬ ∃ D : List (List Int), IsOLH 248 246 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 248 (by decide) (by decide) 2254 56 20 14 (by decide +kernel) D h
  have e0 : x * x + y * y = ((19 : Nat) : Int) * 9711 * (z * z) := by omega
  exact hz (no_sol 19 (by decide) g1_19 g2_19 9711 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_252 : ¬ ∃ D : List (List Int), IsOLH 252 250 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 252 (by decide) (by decide) 2309 51 13 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 63503 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 63503 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_260 : ¬ ∃ D : List (List Int), IsOLH 260 258 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 260 (by decide) (by decide) 2420 46 8 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 7511) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 7511) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 7511 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_264 : ¬ ∃ D : List (List Int), IsOLH 264 262 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 264 (by decide) (by decide) 2476 46 18 12 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 69695 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 69695 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_272 : ¬ ∃ D : List (List Int), IsOLH 272 270 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 272 (by decide) (by decide) 2588 96 24 16 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 31707 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 31707 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_276 : ¬ ∃ D : List (List Int), IsOLH 276 274 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 276 (by decide) (by decide) 2647 37 11 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 76175 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 76175 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_280 : ¬ ∃ D : List (List Int), IsOLH 280 278 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 280 (by decide) (by decide) 2704 74 12 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 8711) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 8711) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 8711 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_284 : ¬ ∃ D : List (List Int), IsOLH 284 282 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 284 (by decide) (by decide) 2763 33 9 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((19 : Nat) : Int) * 12735 * (z * z) := by omega
  exact hz (no_sol 19 (by decide) g1_19 g2_19 12735 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_288 : ¬ ∃ D : List (List Int), IsOLH 288 286 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 288 (by decide) (by decide) 2820 100 8 8 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 82943 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 82943 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_296 : ¬ ∃ D : List (List Int), IsOLH 296 294 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 296 (by decide) (by decide) 2940 30 12 6 (by decide +kernel) D h
  have e0 : x * x + y * y = ((11 : Nat) : Int) * 23895 * (z * z) := by omega
  exact hz (no_sol 11 (by decide) g1_11 g2_11 23895 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_300 : ¬ ∃ D : List (List Int), IsOLH 300 298 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 300 (by decide) (by decide) 2999 75 15 7 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 89999 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 89999 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_308 : ¬ ∃ D : List (List Int), IsOLH 308 306 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 308 (by decide) (by decide) 3120 68 12 10 (by decide +kernel) D h
  have e0 : x * x + y * y = ((103 : Nat) : Int) * 2763 * (z * z) := by omega
  exact hz (no_sol 103 (by decide) g1_103 g2_103 2763 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_312 : ¬ ∃ D : List (List Int), IsOLH 312 310 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 312 (by decide) (by decide) 3180 106 6 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 97343 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 97343 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_316 : ¬ ∃ D : List (List Int), IsOLH 316 314 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 316 (by decide) (by decide) 3243 31 7 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 11095) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 11095) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 11095 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_320 : ¬ ∃ D : List (List Int), IsOLH 320 318 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 320 (by decide) (by decide) 3304 64 32 32 (by decide +kernel) D h
  have e0 : x * x + y * y = ((11 : Nat) : Int) * 27927 * (z * z) := by omega
  exact hz (no_sol 11 (by decide) g1_11 g2_11 27927 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_324 : ¬ ∃ D : List (List Int), IsOLH 324 322 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 324 (by decide) (by decide) 3367 23 9 1 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 104975 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 104975 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_328 : ¬ ∃ D : List (List Int), IsOLH 328 326 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 328 (by decide) (by decide) 3428 102 28 6 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 46107 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 46107 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_332 : ¬ ∃ D : List (List Int), IsOLH 332 330 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 332 (by decide) (by decide) 3492 62 10 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 12247) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 12247) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 12247 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_336 : ¬ ∃ D : List (List Int), IsOLH 336 334 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 336 (by decide) (by decide) 3554 114 18 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 112895 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 112895 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_340 : ¬ ∃ D : List (List Int), IsOLH 340 338 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 340 (by decide) (by decide) 3619 63 9 3 (by decide +kernel) D h
  have e0 : x * x + y * y = ((11 : Nat) : Int) * 31527 * (z * z) := by omega
  exact hz (no_sol 11 (by decide) g1_11 g2_11 31527 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_344 : ¬ ∃ D : List (List Int), IsOLH 344 342 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 344 (by decide) (by decide) 3682 108 16 6 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * ((7 : Nat) : Int) * (((7 : Nat) : Int) * 1035) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 7 (by decide) g2_7 (((7 : Nat) : Int) * 1035) x y z e0
  exact hz (no_sol 7 (by decide) g1_7 g2_7 1035 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_348 : ¬ ∃ D : List (List Int), IsOLH 348 346 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 348 (by decide) (by decide) 3747 89 3 3 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 121103 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 121103 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_356 : ¬ ∃ D : List (List Int), IsOLH 356 354 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 356 (by decide) (by decide) 3878 16 8 4 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 54315 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 54315 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_360 : ¬ ∃ D : List (List Int), IsOLH 360 358 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 360 (by decide) (by decide) 3942 110 20 4 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 129599 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 129599 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_368 : ¬ ∃ D : List (List Int), IsOLH 368 366 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 368 (by decide) (by decide) 4074 118 22 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 15047) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 15047) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 15047 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_372 : ¬ ∃ D : List (List Int), IsOLH 372 370 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 372 (by decide) (by decide) 4142 48 32 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 138383 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 138383 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_380 : ¬ ∃ D : List (List Int), IsOLH 380 378 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 380 (by decide) (by decide) 4275 121 15 7 (by decide +kernel) D h
  have e0 : x * x + y * y = ((127 : Nat) : Int) * 3411 * (z * z) := by omega
  exact hz (no_sol 127 (by decide) g1_127 g2_127 3411 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_384 : ¬ ∃ D : List (List Int), IsOLH 384 382 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 384 (by decide) (by decide) 4344 48 40 0 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 147455 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 147455 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_388 : ¬ ∃ D : List (List Int), IsOLH 388 386 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 388 (by decide) (by decide) 4412 66 8 8 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * ((3 : Nat) : Int) * (((3 : Nat) : Int) * 16727) * (z * z) := by omega
  obtain ⟨x1, y1, e1⟩ := strip_sq 3 (by decide) g2_3 (((3 : Nat) : Int) * 16727) x y z e0
  exact hz (no_sol 3 (by decide) g1_3 g2_3 16727 (by decide) z.natAbs x1 y1 z (Nat.le_refl _) e1)

theorem no_olh_392 : ¬ ∃ D : List (List Int), IsOLH 392 390 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 392 (by decide) (by decide) 4480 88 22 2 (by decide +kernel) D h
  have e0 : x * x + y * y = ((23 : Nat) : Int) * 20043 * (z * z) := by omega
  exact hz (no_sol 23 (by decide) g1_23 g2_23 20043 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_396 : ¬ ∃ D : List (List Int), IsOLH 396 394 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 396 (by decide) (by decide) 4549 77 15 5 (by decide +kernel) D h
  have e0 : x * x + y * y = ((3 : Nat) : Int) * 156815 * (z * z) := by omega
  exact hz (no_sol 3 (by decide) g1_3 g2_3 156815 (by decide) z.natAbs x y z (Nat.le_refl _) e0)

theorem no_olh_400 : ¬ ∃ D : List (List Int), IsOLH 400 398 D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_law 400 (by decide) (by decide) 4618 78 34 6 (by decide +kernel) D h
  have e0 : x * x + y * y = ((7 : Nat) : Int) * 68571 * (z * z) := by omega
  exact hz (no_sol 7 (by decide) g1_7 g2_7 68571 (by decide) z.natAbs x y z (Nat.le_refl _) e0)


/-! ## Every multiple of 4 -/

/-- **The law.** If `4 ∣ n` and a design with `n` runs and `n - 2` columns exists, then
`x² + y² = 3 (n² - 1) z²` has an integer solution with `z ≠ 0`. -/
theorem two_squares_of_four_dvd (n : Nat) (hn : 0 < n) (h4 : n % 4 = 0)
    (rows : List (List Int)) (h : IsOLH n (n - 2) rows) :
    ∃ x y z : Int, z ≠ 0 ∧ x * x + y * y = 3 * ((n : Int) * n - 1) * (z * z) := by
  have hS := dot_self_nonneg (levels n)
  obtain ⟨a, b, c, d, habcd⟩ := four_squares (dot (levels n) (levels n)).toNat
  rw [Int.toNat_of_nonneg hS] at habcd
  exact two_squares_law n hn h4 a b c d habcd rows h

/-- **Criterion.** Let `4 ∣ n` and let `p` be a prime with `p ≡ 3 (mod 4)` (hypotheses `g1`, `g2`)
that divides `3 (n² - 1)` exactly once.  Then no design with `n` runs and `n - 2` columns exists. -/
theorem no_olh_of_prime (n : Nat) (hn : 0 < n) (h4 : n % 4 = 0) (p : Nat) (hp : 1 < p)
    (g1 : ∀ r, r < p → ∀ s, s < p → (r * s) % p = 0 → r = 0 ∨ s = 0)
    (g2 : ∀ r, r < p → ∀ s, s < p → (r * r + s * s) % p = 0 → r = 0 ∧ s = 0)
    (K : Int) (hK : 3 * ((n : Int) * n - 1) = (p : Int) * K) (hKp : K % (p : Int) ≠ 0) :
    ¬ ∃ D : List (List Int), IsOLH n (n - 2) D := by
  intro ⟨D, h⟩
  obtain ⟨x, y, z, hz, e⟩ := two_squares_of_four_dvd n hn h4 D h
  rw [hK] at e
  exact hz (no_sol p hp (good_mul p (by omega) g1) (good_sq p (by omega) g2) K hKp
    z.natAbs x y z (Nat.le_refl _) e)

/-- No multiple of 12 has a design with `n - 2` columns. -/
theorem no_olh_of_twelve_dvd (n : Nat) (hn : 0 < n) (h12 : n % 12 = 0) :
    ¬ ∃ D : List (List Int), IsOLH n (n - 2) D := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 12 * m := ⟨n / 12, by omega⟩
  have e1 : ((12 * m : Nat) : Int) * ((12 * m : Nat) : Int) - 1 = 3 * (48 * ((m : Int) * m)) - 1 := by
    rw [Int.natCast_mul]; grind
  refine no_olh_of_prime (12 * m) hn (by omega) 3 (by decide) (by decide) (by decide)
    (((12 * m : Nat) : Int) * ((12 * m : Nat) : Int) - 1) rfl ?_
  rw [e1]; omega

/-- A design with more columns gives one with fewer, so the bound holds for every `k ≥ n - 2`:
for a multiple of 12, at most `n - 3` columns. -/
theorem kstar_le_of_twelve_dvd (n : Nat) (hn : 0 < n) (h12 : n % 12 = 0) (k : Nat) (hk : n - 2 ≤ k) :
    ¬ ∃ D : List (List Int), IsOLH n k D :=
  fun hD => no_olh_of_twelve_dvd n hn h12 (exists_fewer hk hD)

/-- The same for one of the listed run sizes, e.g. 8 runs: at most 5 columns. -/
theorem kstar_8_le (k : Nat) (hk : 6 ≤ k) : ¬ ∃ D : List (List Int), IsOLH 8 k D :=
  fun hD => no_olh_8 (exists_fewer hk hD)

theorem kstar_20_le (k : Nat) (hk : 18 ≤ k) : ¬ ∃ D : List (List Int), IsOLH 20 k D :=
  fun hD => no_olh_20 (exists_fewer hk hD)

theorem kstar_32_le (k : Nat) (hk : 30 ≤ k) : ¬ ∃ D : List (List Int), IsOLH 32 k D :=
  fun hD => no_olh_32 (exists_fewer hk hD)

#print axioms four_squares
#print axioms two_squares_of_four_dvd
#print axioms no_olh_of_prime
#print axioms no_olh_of_twelve_dvd
#print axioms kstar_le_of_twelve_dvd
#print axioms no_olh_8
#print axioms no_olh_344
#print axioms no_olh_400
#print axioms kstar_32_le

end OLH
