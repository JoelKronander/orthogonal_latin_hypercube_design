import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Theorem4.Cube
import Theorem4.Stack

/-!
# Theorem 4 (a) and (c): from one design to every residue class

* `growth_odd`: for every `K` all large odd `n` have an orthogonal Latin hypercube with `n` runs and `K`
  columns.  Every odd residue class modulo a power of 2 contains a number `q` that is prime to
  `1, …, 3K - 1` (`exists_smallCoprime`, by the Chinese remainder theorem), and an odd number is a cube
  modulo a power of 2 (`cube_root_two_pow`).  The designs are those with `q³` runs (`exists_cube`),
  stacked (`stack_pow_iter`).
* `growth_four_base`: a design with `N ≡ 4 (mod 8)` runs and `K ≤ 2^c` columns, together with `K`
  orthogonal columns of signs of length `N`, gives designs with `K` columns for every multiple of 4
  from `N 2^(c-1)` on, by the product (`exists_prod`) and stacking.

The Chinese remainder theorem is taken from Mathlib.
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

/-- The product of the odd numbers below `m`. -/
def oddProd : Nat → Nat
  | 0 => 1
  | m + 1 => if m % 2 = 1 then m * oddProd m else oddProd m

theorem oddProd_odd : ∀ m, oddProd m % 2 = 1
  | 0 => rfl
  | m + 1 => by
      have ih := oddProd_odd m
      simp only [oddProd]
      split_ifs with h
      · rw [Nat.mul_mod, h, ih]
      · exact ih

theorem dvd_oddProd : ∀ m d, d % 2 = 1 → d < m → d ∣ oddProd m
  | 0, d, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, d, hd, h => by
      simp only [oddProd]
      by_cases hdm : d = m
      · subst hdm
        simp only [hd, ↓reduceIte]
        exact Nat.dvd_mul_right _ _
      · have ih := dvd_oddProd m d hd (by omega)
        split_ifs
        · exact Dvd.dvd.mul_left ih m
        · exact ih

/-- An odd number that is congruent to 1 modulo the product of the odd numbers below `m` is prime to
`1, …, m - 1`. -/
theorem smallCoprime_of_mod {q m : Nat} (hodd : q % 2 = 1) (h1 : q % oddProd m = 1 % oddProd m) :
    SmallCoprime q m := by
  have hP : Nat.gcd q (oddProd m) = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, h1, ← Nat.gcd_rec, Nat.gcd_one_right]
  have h2 : Nat.gcd q 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, hodd]
    exact Nat.gcd_one_left 2
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd1 hdm
    rcases Nat.mod_two_eq_zero_or_one d with he | ho
    · obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
      exact Nat.Coprime.mul_right h2 (ih e (by omega) (by omega) (by omega))
    · exact Nat.Coprime.coprime_dvd_right (dvd_oddProd m d ho hdm) hP

/-- Every odd residue class modulo a power of 2 contains a number `q ≥ 2` that is prime to
`1, …, m - 1`: by the Chinese remainder theorem, a number in the class that is congruent to 1 modulo
the product of the odd numbers below `m`. -/
theorem exists_smallCoprime (k a m : Nat) (ha : a % 2 = 1) :
    ∃ q : Nat, 2 ≤ q ∧ SmallCoprime q m ∧ q % 2 ^ (k + 1) = a % 2 ^ (k + 1) := by
  have hPodd := oddProd_odd m
  have hco : Nat.Coprime (2 ^ (k + 1)) (oddProd m) :=
    Nat.Coprime.pow_left (k + 1) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  obtain ⟨q₀, h01, h02⟩ := Nat.chineseRemainder hco a 1
  have h01' : q₀ % 2 ^ (k + 1) = a % 2 ^ (k + 1) := h01
  have h02' : q₀ % oddProd m = 1 % oddProd m := h02
  have h2k : 2 ≤ 2 ^ (k + 1) := by
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ]; omega
  have h2le : 2 ≤ 2 ^ (k + 1) * oddProd m :=
    Nat.le_trans h2k (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨q₀ + 2 ^ (k + 1) * oddProd m, by omega, smallCoprime_of_mod ?_ ?_, ?_⟩
  · have h2 : (q₀ + 2 ^ (k + 1) * oddProd m) % 2 ^ (k + 1) % 2 = (q₀ + 2 ^ (k + 1) * oddProd m) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h3 : a % 2 ^ (k + 1) % 2 = a % 2 :=
      Nat.mod_mod_of_dvd a ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [← h2, Nat.add_mul_mod_self_left, h01', h3, ha]
  · rw [Nat.add_mul_mod_self_right]; exact h02'
  · rw [Nat.add_mul_mod_self_left]; exact h01'

theorem growth_odd_aux (c K : Nat) (hc : 1 ≤ c) (hK : K ≤ 2 ^ c) :
    ∀ r : Nat, ∃ n₀ : Nat, ∀ n : Nat, n % 2 = 1 → n % 2 ^ (c + 1) < r → n₀ ≤ n →
      ∃ D : List (List Int), IsOLH n K D
  | 0 => ⟨0, fun n _ h _ => absurd h (Nat.not_lt_zero _)⟩
  | r + 1 => by
      obtain ⟨n₀, ih⟩ := growth_odd_aux c K hc hK r
      by_cases hr : r % 2 = 1
      · obtain ⟨b, hb, hb3⟩ := cube_root_two_pow r hr (c + 1)
        obtain ⟨q, hq2, hq, hqb⟩ := exists_smallCoprime c b (3 * K) hb
        have hq3 : (q * q * q) % 2 ^ (c + 1) = r % 2 ^ (c + 1) := (cube_mod hqb).trans hb3
        refine ⟨max n₀ (q * q * q), fun n hodd hlt hn => ?_⟩
        by_cases hnr : n % 2 ^ (c + 1) < r
        · exact ih n hodd hnr (Nat.le_trans (Nat.le_max_left _ _) hn)
        · have hnr' : n % 2 ^ (c + 1) = r := by omega
          have hmod : n % 2 ^ (c + 1) = (q * q * q) % 2 ^ (c + 1) := by
            rw [hq3, ← hnr', Nat.mod_mod]
          obtain ⟨t, rfl⟩ := exists_add_mul_of_mod_eq hmod (Nat.le_trans (Nat.le_max_right _ _) hn)
          exact stack_pow_iter c (q * q * q) K hc hK (exists_fewer (by omega) (exists_cube (by omega) hq)) t
      · refine ⟨n₀, fun n hodd hlt hn => ?_⟩
        have hpar : n % 2 ^ (c + 1) % 2 = n % 2 :=
          Nat.mod_mod_of_dvd n ⟨2 ^ c, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact ih n hodd (by omega) hn

/-- **Growth for odd run sizes**: for every `K`, every sufficiently large odd run size has an
orthogonal Latin hypercube with `K` columns. -/
theorem growth_odd (K : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n % 2 = 1 → n₀ ≤ n → ∃ D : List (List Int), IsOLH n K D := by
  have hK : K ≤ 2 ^ (K + 1) := by
    have h1 : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨n₀, h⟩ := growth_odd_aux (K + 1) K (by omega) hK (2 ^ (K + 1 + 1))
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

end OLH
