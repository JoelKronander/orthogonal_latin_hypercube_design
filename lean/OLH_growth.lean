import OLH_many
import OLH_stack
import OLH_cube

/-!
# Growth of the number of orthogonal columns

Two theorems, each with its classical inputs written out as hypotheses.

* `growth_odd`: if every odd residue class modulo a power of 2 contains arbitrarily large primes
  (Dirichlet's theorem for these moduli, `DirichletTwoPowers`), then for every `K` all large odd `n` have an
  orthogonal Latin hypercube with `n` runs and `K` columns.
* `growth_four`: if for every `K` there is a design with `K` columns and `N ≡ 4 (mod 8)` runs together with
  `K` orthogonal sign columns of length `N`, then for every `K` all large multiples of 4 have a design with
  `K` columns.  `growth_four_of_arrays` gets the design from an orthogonal array with `2 m²` symbols.

Everything between the hypotheses and the conclusions is proved here: the designs with `q³` runs
(`exists_cube`), the designs from orthogonal arrays (`oa_isOLH`), the product (`exists_prod`), stacking for
every power of 2 (`stack_pow_iter`), and the arithmetic (cube roots of odd numbers modulo powers of 2,
multiples of `N` in every class of multiples of 4).

Core Lean only.
-/

namespace OLH

/-! ## Congruences -/

theorem nat_mod_eq_of_int {M x y : Nat} (u : Int) (h : (x : Int) = (y : Int) + (M : Int) * u) :
    x % M = y % M := by
  have h1 : ((x : Int) - (y : Int)) % (M : Int) = 0 := Int.emod_eq_zero_of_dvd ⟨u, by rw [h]; grind⟩
  have h2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h2
  exact Int.ofNat.inj h2

theorem exists_add_mul_of_mod_eq {M x y : Nat} (h : x % M = y % M) (hle : y ≤ x) :
    ∃ t, x = y + M * t := by
  have hx := Nat.div_add_mod x M
  have hy := Nat.div_add_mod y M
  have hd : M * (y / M) ≤ M * (x / M) := Nat.mul_le_mul_left M (Nat.div_le_div_right hle)
  refine ⟨x / M - y / M, ?_⟩
  rw [Nat.mul_sub]
  omega

theorem cube_mod {M q b : Nat} (h : q % M = b % M) : (q * q * q) % M = (b * b * b) % M := by
  have h2 : (q * q) % M = (b * b) % M := by rw [Nat.mul_mod, h, ← Nat.mul_mod]
  rw [Nat.mul_mod, h2, h, ← Nat.mul_mod]

/-- Every odd number is a cube modulo `2^(j+1)`. -/
theorem cube_root_aux (a : Nat) (ha : a % 2 = 1) :
    ∀ j : Nat, ∃ (b : Nat) (u : Int), b % 2 = 1 ∧ (b : Int) * b * b = a + 2 * ((2 ^ j : Nat) : Int) * u
  | 0 => ⟨1, -((a / 2 : Nat) : Int), by decide, by
      have e : ((2 ^ 0 : Nat) : Int) = 1 := rfl
      rw [e]
      omega⟩
  | j + 1 => by
      obtain ⟨b, u, hb, h⟩ := cube_root_aux a ha j
      rw [Nat.pow_succ]
      generalize 2 ^ j = p at h ⊢
      rcases Int.emod_two_eq u with hu | hu
      · obtain ⟨w, rfl⟩ : ∃ w, u = 2 * w := ⟨u / 2, by omega⟩
        refine ⟨b, w, hb, ?_⟩
        rw [h]
        push_cast
        grind
      · obtain ⟨w, rfl⟩ : ∃ w, u = 2 * w + 1 := ⟨u / 2, by omega⟩
        obtain ⟨β, hβ⟩ : ∃ β : Int, (b : Int) = 2 * β + 1 := ⟨((b / 2 : Nat) : Int), by omega⟩
        refine ⟨b + 2 * p, w + 2 + 6 * β + 6 * β * β + 3 * (2 * β + 1) * (p : Int) + 2 * (p : Int) * (p : Int),
          by omega, ?_⟩
        push_cast
        rw [hβ] at h ⊢
        grind

theorem cube_root_two_pow (a : Nat) (ha : a % 2 = 1) :
    ∀ k : Nat, ∃ b : Nat, b % 2 = 1 ∧ (b * b * b) % 2 ^ k = a % 2 ^ k
  | 0 => ⟨1, by decide, by simp [Nat.mod_one]⟩
  | j + 1 => by
      obtain ⟨b, u, hb, h⟩ := cube_root_aux a ha j
      refine ⟨b, hb, nat_mod_eq_of_int u ?_⟩
      rw [Nat.pow_succ]
      push_cast
      rw [h]
      push_cast
      grind

/-! ## Odd run sizes -/

/-- Dirichlet's theorem for the moduli `2^k`, as a hypothesis: every odd residue class contains
arbitrarily large primes. -/
def DirichletTwoPowers : Prop :=
  ∀ k a bound : Nat, a % 2 = 1 → ∃ q : Nat, IsPrime q ∧ bound ≤ q ∧ q % 2 ^ k = a % 2 ^ k

theorem growth_odd_aux (hD : DirichletTwoPowers) (c K : Nat) (hc : 1 ≤ c) (hK : K ≤ 2 ^ c) :
    ∀ r : Nat, ∃ n₀ : Nat, ∀ n : Nat, n % 2 = 1 → n % 2 ^ (c + 1) < r → n₀ ≤ n →
      ∃ D : List (List Int), IsOLH n K D
  | 0 => ⟨0, fun n _ h _ => absurd h (Nat.not_lt_zero _)⟩
  | r + 1 => by
      obtain ⟨n₀, ih⟩ := growth_odd_aux hD c K hc hK r
      by_cases hr : r % 2 = 1
      · obtain ⟨b, hb, hb3⟩ := cube_root_two_pow r hr (c + 1)
        obtain ⟨q, hq, hqK, hqb⟩ := hD (c + 1) b (3 * K) hb
        have hq3 : (q * q * q) % 2 ^ (c + 1) = r % 2 ^ (c + 1) := (cube_mod hqb).trans hb3
        refine ⟨max n₀ (q * q * q), fun n hodd hlt hn => ?_⟩
        by_cases hnr : n % 2 ^ (c + 1) < r
        · exact ih n hodd hnr (Nat.le_trans (Nat.le_max_left _ _) hn)
        · have hnr' : n % 2 ^ (c + 1) = r := by omega
          have hmod : n % 2 ^ (c + 1) = (q * q * q) % 2 ^ (c + 1) := by
            rw [hq3, ← hnr', Nat.mod_mod]
          obtain ⟨t, rfl⟩ := exists_add_mul_of_mod_eq hmod (Nat.le_trans (Nat.le_max_right _ _) hn)
          exact stack_pow_iter c (q * q * q) K hc hK (exists_fewer (by omega) (exists_cube hq)) t
      · refine ⟨n₀, fun n hodd hlt hn => ?_⟩
        have hpar : n % 2 ^ (c + 1) % 2 = n % 2 :=
          Nat.mod_mod_of_dvd n ⟨2 ^ c, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact ih n hodd (by omega) hn

/-- **Growth for odd run sizes**, given Dirichlet's theorem for the moduli `2^k`. -/
theorem growth_odd (hD : DirichletTwoPowers) (K : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n % 2 = 1 → n₀ ≤ n → ∃ D : List (List Int), IsOLH n K D := by
  have hK : K ≤ 2 ^ (K + 1) := by
    have h1 : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨n₀, h⟩ := growth_odd_aux hD (K + 1) K (by omega) hK (2 ^ (K + 1 + 1))
  exact ⟨n₀, fun n hodd hn => h n hodd (Nat.mod_lt _ (Nat.two_pow_pos _)) hn⟩

/-! ## Multiples of 4 -/

/-- For `N ≡ 4 (mod 8)`, every multiple of 4 is congruent modulo `2^(k+2)` to `N r` with `r < 2^k`. -/
theorem lift_four (N n : Nat) (hN : N % 8 = 4) (hn : n % 4 = 0) :
    ∀ k : Nat, ∃ (r : Nat) (u : Int), r < 2 ^ k ∧ (N : Int) * r = n + 4 * ((2 ^ k : Nat) : Int) * u
  | 0 => ⟨0, -((n / 4 : Nat) : Int), by decide, by
      have e : ((2 ^ 0 : Nat) : Int) = 1 := rfl
      rw [e]
      omega⟩
  | k + 1 => by
      obtain ⟨r, u, hr, h⟩ := lift_four N n hN hn k
      rw [Nat.pow_succ]
      generalize 2 ^ k = p at hr h ⊢
      rcases Int.emod_two_eq u with hu | hu
      · obtain ⟨w, rfl⟩ : ∃ w, u = 2 * w := ⟨u / 2, by omega⟩
        refine ⟨r, w, by omega, ?_⟩
        rw [h]
        push_cast
        grind
      · obtain ⟨w, rfl⟩ : ∃ w, u = 2 * w + 1 := ⟨u / 2, by omega⟩
        obtain ⟨ν, hν⟩ : ∃ ν : Int, (N : Int) = 8 * ν + 4 := ⟨((N / 8 : Nat) : Int), by omega⟩
        refine ⟨r + p, w + 1 + ν, by omega, ?_⟩
        push_cast
        rw [hν] at h ⊢
        grind

/-- A design with `K` columns and `N ≡ 4 (mod 8)` runs, with `K` orthogonal sign columns of length `N`,
gives designs with `K` columns for every multiple of 4 from `N 2^k` on, when `K ≤ 2^(k+1)`. -/
theorem growth_four_base {N K k : Nat} (hN : N % 8 = 4) (hK : K ≤ 2 ^ (k + 1))
    (hD : ∃ D : List (List Int), IsOLH N K D) (hA : ∃ A : Nat → Nat → Int, IsOrthSigns N K A) :
    ∀ n : Nat, n % 4 = 0 → N * 2 ^ k ≤ n → ∃ D : List (List Int), IsOLH n K D := by
  intro n h4 hn
  obtain ⟨r, u, hr, hru⟩ := lift_four N n hN h4 k
  have hmod : (N * r) % 2 ^ (k + 1 + 1) = n % 2 ^ (k + 1 + 1) := by
    apply nat_mod_eq_of_int u
    rw [Nat.pow_succ, Nat.pow_succ]
    push_cast
    rw [hru]
    push_cast
    grind
  have hle : N * r ≤ n := Nat.le_trans (Nat.mul_le_mul_left N (Nat.le_of_lt hr)) hn
  obtain ⟨t, rfl⟩ := exists_add_mul_of_mod_eq hmod.symm hle
  exact stack_pow_iter (k + 1) (N * r) K (by omega) hK (exists_prod r hD hA) t

/-- **Growth for multiples of 4**, given for every `K` a design with `K` columns and `N ≡ 4 (mod 8)` runs
together with `K` orthogonal sign columns of length `N`. -/
theorem growth_four
    (h : ∀ K : Nat, ∃ N : Nat, N % 8 = 4 ∧ (∃ D : List (List Int), IsOLH N K D)
      ∧ (∃ A : Nat → Nat → Int, IsOrthSigns N K A)) (K : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n % 4 = 0 → n₀ ≤ n → ∃ D : List (List Int), IsOLH n K D := by
  obtain ⟨N, hN, hD, hA⟩ := h K
  have hK : K ≤ 2 ^ (K + 1) := by
    have h1 : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
    omega
  exact ⟨N * 2 ^ K, growth_four_base hN hK hD hA⟩

/-- The same, with the designs taken from orthogonal arrays of strength two with `2 m²` symbols, `m` odd
(Lemma 2), and sign columns of length `4 m⁴`. -/
theorem growth_four_of_arrays
    (h : ∀ K : Nat, ∃ m : Nat, m % 2 = 1 ∧ (∃ B : Nat → Nat → Nat, IsOA (2 * m * m) (K + 1) B)
      ∧ (∃ A : Nat → Nat → Int, IsOrthSigns ((2 * m * m) * (2 * m * m)) K A)) (K : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n % 4 = 0 → n₀ ≤ n → ∃ D : List (List Int), IsOLH n K D := by
  apply growth_four
  intro K
  obtain ⟨m, hm, hB, hA⟩ := h K
  refine ⟨(2 * m * m) * (2 * m * m), ?_, exists_fewer (by omega) (exists_of_oa hB), hA⟩
  have hw : (m * m) % 2 = 1 := by rw [Nat.mul_mod, hm]
  have e : (2 * m * m) * (2 * m * m) = 4 * ((m * m) * (m * m)) := by
    rw [Nat.mul_assoc 2 m m, Nat.mul_mul_mul_comm]
  have hww : ((m * m) * (m * m)) % 2 = 1 := by rw [Nat.mul_mod, hw]
  rw [e]
  omega

/-- **Growth for all admissible run sizes**, given the hypotheses of `growth_odd` and `growth_four`. -/
theorem growth_all (hD : DirichletTwoPowers)
    (h : ∀ K : Nat, ∃ N : Nat, N % 8 = 4 ∧ (∃ D : List (List Int), IsOLH N K D)
      ∧ (∃ A : Nat → Nat → Int, IsOrthSigns N K A)) (K : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n % 4 ≠ 2 → n₀ ≤ n → ∃ D : List (List Int), IsOLH n K D := by
  obtain ⟨a, ha⟩ := growth_odd hD K
  obtain ⟨b, hb⟩ := growth_four h K
  refine ⟨max a b, fun n hn hle => ?_⟩
  have h1 : a ≤ n := Nat.le_trans (Nat.le_max_left _ _) hle
  have h2 : b ≤ n := Nat.le_trans (Nat.le_max_right _ _) hle
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
  · exact hb n (by omega) h2
  · exact ha n h0 h1

#check @growth_odd
#print axioms growth_odd
#check @growth_four
#print axioms growth_four
#check @growth_four_of_arrays
#print axioms growth_four_of_arrays
#check @growth_all
#print axioms growth_all

end OLH
