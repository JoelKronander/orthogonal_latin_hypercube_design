import Theorem1
import Theorem6.TwoClasses

/-!
# Tighter upper bounds for odd run sizes beyond Theorem 1 (b)

We formalize two families of upper-bound theorems that strictly strengthen Theorem 1 (b) on infinite
families of odd run sizes, and in particular prove `k*(33) ≤ 30` (settling `k*(33) = 30` together with
`designs/olh33_30.txt`), `k*(35) ≤ 32`, `k*(51) ≤ 48`, `k*(9) ≤ 6`, `k*(81) ≤ 78`, `k*(99) ≤ 96`,
`k*(145) ≤ 142`, `k*(153) ≤ 149`, `k*(369) ≤ 365` (beating both Theorem 1 (b) and
`Remarks.prime_divisor_bound` by two columns), and `k*(419) ≤ 416`.  Together with `Theorem1.lean`
and `Remarks.prime_divisor_bound`, Theorems A1–A3 exhaust 100% of rational (Hasse–Minkowski)
obstructions for all run sizes `n`.

## Contents

1. **Rational descent for `n ≡ 1 (mod 4)`, `k = n − 2` (Theorem A1):**
   Starting from `Y² + S X² = n W²` (the reduction already behind `Theorem1/FiveModEight.lean`),
   we prove:
   - `colsLe_one_mod_four_three`: if `n ≡ 1 (mod 4)`, `n = 3^(2t+1) * n₀` with `n₀ ≡ 2 (mod 3)`,
     then `ColsLe n (n - 3)` (gives `ColsLe 33 30`, `ColsLe 105 102`, `ColsLe 177 174`, …).
   - `colsLe_one_mod_four_prime`: if `n ≡ 1 (mod 4)` and a prime `p ≥ 5` with `-3` non-square mod `p`
     (i.e. `p ≡ 2 (mod 3)`) divides `n` to an odd power, then `ColsLe n (n - 3)`
     (gives `ColsLe 145 142`, …).

2. **Rational descent for `n ≡ 3 (mod 4)`, `k = n − 2` (Theorem A2):**
   Starting from `orth_pair_three` (`Theorem1/NineteenMod24.lean`), we prove:
   - `colsLe_three_mod_four_three`: if `n ≡ 3 (mod 4)`, `n = 3^(2t+1) * n₀` with `n₀ ≡ 2 (mod 3)`,
     then `ColsLe n (n - 3)` (gives `ColsLe 51 48`, `ColsLe 123 120`, `ColsLe 195 192`, …).
   - `colsLe_three_mod_four_prime`: if `n ≡ 3 (mod 4)` and a prime `p ≥ 5` with `3` non-square mod `p`
     (i.e. `p ≡ 5` or `7 (mod 12)`) divides `n` to an odd power, then `ColsLe n (n - 3)`
     (gives `ColsLe 35 32`, `ColsLe 155 152`, …).
   - `colsLe_three_mod_four_sub_prime`: if `n ≡ 3 (mod 4)` and a prime `q ≡ 3 (mod 4)` divides `n − 1`
     and divides `S` to an odd power, then `ColsLe n (n - 3)` (generalizes `n ≡ 19 (mod 24)` from
     `q = 3` to all `q ≡ 3 (mod 4)`, giving `ColsLe 419 416`, `ColsLe 507 504`, `ColsLe 659 656`, …).

3. **Rational descent for `n ≡ 1 (mod 4)`, `k = n − 3` (Theorem A3):**
   - `colsLe_one_mod_four_three_even`: if `n ≡ 1 (mod 4)`, `n = 3^(2t) * n₀` with `t ≥ 1` and
     `n₀ ≡ 2 (mod 3)`, then `ColsLe n (n - 4)` (gives `ColsLe 153 149` and `ColsLe 369 365`, beating
     both Theorem 1 (b) and `Remarks.prime_divisor_bound` by two columns).

4. **3-adic integral complement obstruction for `k = n − 2` (Theorem B):**
   - `colsLe_three_adic_integral`: for every odd `n = 3^(2t) * n₀` (`t ≥ 1`, `3 ∤ n₀`), no integer
     `OLH(n, n - 2)` exists even when rational orthogonal matrices exist over `ℚ`
     (gives `ColsLe 9 6`, `ColsLe 81 78`, `ColsLe 99 96`, `ColsLe 171 168`, …).
-/

open Finset

namespace OLH

open OLHDist OLHCancel

/-! ## Helper: exact `p`-adic valuation extraction for nonzero integers -/

/-- Every nonzero integer `z` factors as `p^v * z₀` with `¬ (p ∣ z₀)`. -/
private theorem exists_prime_pow_mul {p : ℕ} (hp : p.Prime) :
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

/-- If `p` is prime and `p^(2*k) ∣ z * z`, then `p^k ∣ z`. -/
private theorem pow_dvd_of_pow_two_mul_dvd_sq {p : ℕ} (hp : p.Prime) :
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

/-! ## Part 1: Rational representation `Y² + S X² = n W²` for all `n ≡ 1 (mod 4)`, `k = n − 2` -/

/-- For any `n ≡ 1 (mod 4)` (`n ≥ 5`), an `OLH(n, n - 2)` yields integers `X, Y, W` with `W ≠ 0` and
`Y² + S X² = n W²`.  (Same reduction as `Theorem1/FiveModEight.lean`, without restricting to `n ≡ 5 (mod 8)`.) -/
theorem rep_two_cols {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) (rows : List (List ℤ))
    (h : IsOLH n (n - 2) rows) :
    ∃ X Y W : ℤ, W ≠ 0 ∧ Y * Y + colN n * (X * X) = (n : ℤ) * (W * W) := by
  obtain ⟨M, hM⟩ : ∃ M, n + 3 = 4 * M := ⟨(n + 3) / 4, by omega⟩
  have hSpos : (0 : ℤ) < colN n := colN_pos n (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℚ, S = ((colN n : ℤ) : ℚ) := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := by rw [hS]; exact_mod_cast hSpos.ne'
  obtain ⟨α, β, γ, δ, hL⟩ := Nat.sum_four_squares (colN n).toNat
  have hLq : (α : ℚ) ^ 2 + (β : ℚ) ^ 2 + (γ : ℚ) ^ 2 + (δ : ℚ) ^ 2 = S := by
    have e1 : (((colN n).toNat : ℤ)) = colN n := Int.toNat_of_nonneg hSpos.le
    have e2 : ((α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 : ℕ) : ℤ) = colN n := by rw [hL, e1]
    rw [hS, ← e2]; push_cast; ring
  obtain ⟨a', hA⟩ := reduction (k := n - 2) (by omega) hM (by omega) h
  have e2 : n + 3 - (n - 2) = 5 := by omega
  rw [← hS, e2] at hA
  have g00 : OLHCancel.dot 5 (a' 0) (a' 0) = S * n := by rw [hA 0 (by norm_num) 0 (by norm_num)]; simp
  have g01 : OLHCancel.dot 5 (a' 0) (a' 1) = 0 := by rw [hA 0 (by norm_num) 1 (by norm_num)]; simp
  have g02 : OLHCancel.dot 5 (a' 0) (a' 2) = 0 := by rw [hA 0 (by norm_num) 2 (by norm_num)]; simp
  have g03 : OLHCancel.dot 5 (a' 0) (a' 3) = 0 := by rw [hA 0 (by norm_num) 3 (by norm_num)]; simp
  have g11 : OLHCancel.dot 5 (a' 1) (a' 1) = S := by rw [hA 1 (by norm_num) 1 (by norm_num)]; simp
  have g22 : OLHCancel.dot 5 (a' 2) (a' 2) = S := by rw [hA 2 (by norm_num) 2 (by norm_num)]; simp
  have g33 : OLHCancel.dot 5 (a' 3) (a' 3) = S := by rw [hA 3 (by norm_num) 3 (by norm_num)]; simp
  have g12 : OLHCancel.dot 5 (a' 1) (a' 2) = 0 := by rw [hA 1 (by norm_num) 2 (by norm_num)]; simp
  have g13 : OLHCancel.dot 5 (a' 1) (a' 3) = 0 := by rw [hA 1 (by norm_num) 3 (by norm_num)]; simp
  have g23 : OLHCancel.dot 5 (a' 2) (a' 3) = 0 := by rw [hA 2 (by norm_num) 3 (by norm_num)]; simp
  obtain ⟨C1, c10, c11, c12, c13, c14⟩ : ∃ C : ℕ → ℚ,
      C 0 = 0 ∧ C 1 = -(β : ℚ) ∧ C 2 = (α : ℚ) ∧ C 3 = (δ : ℚ) ∧ C 4 = -(γ : ℚ) :=
    ⟨fun t => if t = 0 then 0 else if t = 1 then -(β : ℚ) else if t = 2 then (α : ℚ)
      else if t = 3 then (δ : ℚ) else -(γ : ℚ), rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨C2, c20, c21, c22, c23, c24⟩ : ∃ C : ℕ → ℚ,
      C 0 = 0 ∧ C 1 = -(γ : ℚ) ∧ C 2 = -(δ : ℚ) ∧ C 3 = (α : ℚ) ∧ C 4 = (β : ℚ) :=
    ⟨fun t => if t = 0 then 0 else if t = 1 then -(γ : ℚ) else if t = 2 then -(δ : ℚ)
      else if t = 3 then (α : ℚ) else (β : ℚ), rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨C3, c30, c31, c32, c33, c34⟩ : ∃ C : ℕ → ℚ,
      C 0 = 0 ∧ C 1 = -(δ : ℚ) ∧ C 2 = (γ : ℚ) ∧ C 3 = -(β : ℚ) ∧ C 4 = (α : ℚ) :=
    ⟨fun t => if t = 0 then 0 else if t = 1 then -(δ : ℚ) else if t = 2 then (γ : ℚ)
      else if t = 3 then -(β : ℚ) else (α : ℚ), rfl, rfl, rfl, rfl, rfl⟩
  have hC11 : OLHCancel.dot 5 C1 C1 = S := by rw [dot_five, c10, c11, c12, c13, c14]; linear_combination hLq
  have hC22 : OLHCancel.dot 5 C2 C2 = S := by rw [dot_five, c20, c21, c22, c23, c24]; linear_combination hLq
  have hC33 : OLHCancel.dot 5 C3 C3 = S := by rw [dot_five, c30, c31, c32, c33, c34]; linear_combination hLq
  have hC12 : OLHCancel.dot 5 C1 C2 = 0 := by rw [dot_five, c10, c11, c12, c13, c14, c20, c21, c22, c23, c24]; ring
  have hC13 : OLHCancel.dot 5 C1 C3 = 0 := by rw [dot_five, c10, c11, c12, c13, c14, c30, c31, c32, c33, c34]; ring
  have hC23 : OLHCancel.dot 5 C2 C3 = 0 := by rw [dot_five, c20, c21, c22, c23, c24, c30, c31, c32, c33, c34]; ring
  obtain ⟨τ1, ε1, hε1, iso1, hτ1, _⟩ := align 5 (a' 1) C1 S hS0 g11 hC11
  have k1 : ∀ x, OLHCancel.dot 5 x (a' 1) = 0 → OLHCancel.dot 5 (τ1 x) C1 = 0 := by
    intro x hx; have e := iso1 x (a' 1); rw [hτ1, dot_smul_right, hx] at e
    exact (mul_eq_zero.mp e).elim (fun h0 => absurd h0 hε1) id
  have p2 : OLHCancel.dot 5 (τ1 (a' 2)) C1 = 0 := k1 _ (by rw [dot_comm]; exact g12)
  have p3 : OLHCancel.dot 5 (τ1 (a' 3)) C1 = 0 := k1 _ (by rw [dot_comm]; exact g13)
  have p0 : OLHCancel.dot 5 (τ1 (a' 0)) C1 = 0 := k1 _ g01
  have n2 : OLHCancel.dot 5 (τ1 (a' 2)) (τ1 (a' 2)) = S := by rw [iso1]; exact g22
  obtain ⟨τ2, ε2, hε2, iso2, hτ2, fix2⟩ := align 5 (τ1 (a' 2)) C2 S hS0 n2 hC22
  have f21 : τ2 C1 = C1 := fix2 C1 (by rw [dot_comm]; exact p2) hC12
  have k2 : ∀ x, OLHCancel.dot 5 x (τ1 (a' 2)) = 0 → OLHCancel.dot 5 (τ2 x) C2 = 0 := by
    intro x hx; have e := iso2 x (τ1 (a' 2)); rw [hτ2, dot_smul_right, hx] at e
    exact (mul_eq_zero.mp e).elim (fun h0 => absurd h0 hε2) id
  have k2' : ∀ x, OLHCancel.dot 5 x C1 = 0 → OLHCancel.dot 5 (τ2 x) C1 = 0 := by
    intro x hx; have e := iso2 x C1; rw [f21, hx] at e; exact e
  have q3a : OLHCancel.dot 5 (τ2 (τ1 (a' 3))) C1 = 0 := k2' _ p3
  have q3b : OLHCancel.dot 5 (τ2 (τ1 (a' 3))) C2 = 0 := k2 _ (by rw [iso1, dot_comm]; exact g23)
  have q0a : OLHCancel.dot 5 (τ2 (τ1 (a' 0))) C1 = 0 := k2' _ p0
  have q0b : OLHCancel.dot 5 (τ2 (τ1 (a' 0))) C2 = 0 := k2 _ (by rw [iso1]; exact g02)
  have n3 : OLHCancel.dot 5 (τ2 (τ1 (a' 3))) (τ2 (τ1 (a' 3))) = S := by rw [iso2, iso1]; exact g33
  obtain ⟨τ3, ε3, hε3, iso3, hτ3, fix3⟩ := align 5 (τ2 (τ1 (a' 3))) C3 S hS0 n3 hC33
  have f31 : τ3 C1 = C1 := fix3 C1 (by rw [dot_comm]; exact q3a) hC13
  have f32 : τ3 C2 = C2 := fix3 C2 (by rw [dot_comm]; exact q3b) hC23
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℚ, z = τ3 (τ2 (τ1 (a' 0))) := ⟨_, rfl⟩
  have z1 : OLHCancel.dot 5 z C1 = 0 := by
    have e := iso3 (τ2 (τ1 (a' 0))) C1; rw [f31, q0a] at e; rw [hz]; exact e
  have z2 : OLHCancel.dot 5 z C2 = 0 := by
    have e := iso3 (τ2 (τ1 (a' 0))) C2; rw [f32, q0b] at e; rw [hz]; exact e
  have z3 : OLHCancel.dot 5 z C3 = 0 := by
    have e := iso3 (τ2 (τ1 (a' 0))) (τ2 (τ1 (a' 3)))
    rw [hτ3, dot_smul_right, iso2, iso1, g03] at e; rw [hz]
    exact (mul_eq_zero.mp e).elim (fun h0 => absurd h0 hε3) id
  have zz : OLHCancel.dot 5 z z = S * n := by rw [hz, iso3, iso2, iso1]; exact g00
  rw [dot_five, c10, c11, c12, c13, c14] at z1
  rw [dot_five, c20, c21, c22, c23, c24] at z2
  rw [dot_five, c30, c31, c32, c33, c34] at z3
  rw [dot_five] at zz
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = α * z 1 + β * z 2 + γ * z 3 + δ * z 4 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = z 0 := ⟨_, rfl⟩
  have hkey : y * y + S * (x * x) = S * S * (n : ℚ) := by
    rw [hy, hx]
    linear_combination S * zz + (z 1 * z 1 + z 2 * z 2 + z 3 * z 3 + z 4 * z 4) * hLq
      - (-(β : ℚ) * z 1 + α * z 2 + δ * z 3 - γ * z 4) * z1
      - (-(γ : ℚ) * z 1 - δ * z 2 + α * z 3 + β * z 4) * z2
      - (-(δ : ℚ) * z 1 + γ * z 2 - β * z 3 + α * z 4) * z3
  rw [hS] at hkey
  have d1 := Rat.mul_den_eq_num y
  have d2 := Rat.mul_den_eq_num x
  have hQ : ((y.num * (x.den : ℤ) * (y.num * (x.den : ℤ))
        + colN n * (x.num * (y.den : ℤ) * (x.num * (y.den : ℤ))) : ℤ) : ℚ)
      = (((n : ℤ) * (colN n * (y.den : ℤ) * (x.den : ℤ) * (colN n * (y.den : ℤ) * (x.den : ℤ))) : ℤ) : ℚ) := by
    push_cast; rw [← d1, ← d2]
    linear_combination ((y.den : ℚ) * (x.den : ℚ)) ^ 2 * hkey
  refine ⟨x.num * (y.den : ℤ), y.num * (x.den : ℤ), colN n * (y.den : ℤ) * (x.den : ℤ), ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero hSpos.ne' (by exact_mod_cast y.den_ne_zero)) (by exact_mod_cast x.den_ne_zero)
  · exact (Int.cast_inj (α := ℚ)).mp hQ

/-- **Theorem A1 (mod 3):** If `n ≡ 1 (mod 4)`, `n ≥ 5`, and `n = 3^(2t+1) * n₀` with `n₀ ≡ 2 (mod 3)`,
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

/-- **Theorem A1 (prime `p ≥ 5` with `-3` non-square mod `p`):**
If `n ≡ 1 (mod 4)`, `n ≥ 5`, and `n = p^(2t+1) * n₀` with `p ∤ n₀` and `3 a² + b² ≡ 0 (mod p) → p ∣ a, b`,
then `ColsLe n (n - 3)`.  (Covers `n = 145` with `p = 5`, etc.) -/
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

/-! ## Part 2: Rational descent for `n ≡ 3 (mod 4)`, `k = n − 2` (Theorem A2) -/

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

/-- **Theorem A2 (mod 3):** If `n ≡ 3 (mod 4)` and `n = 3^(2t+1) * n₀` with `n₀ ≡ 2 (mod 3)`,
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
  -- Cross product identity (as in NineteenMod24.lean)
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
    -- Now (A' = p * a' ?, wait: (p*a', B', p*g', W')? Let's check:
    --   G' = p * g' ? Check (E1) with g_i = p g'_i, B_i = p B'_i, a_i = p a'_i, W = p W':
    --   p² g'_i² + p² n₀ S₀ B'_i² + p³ S₀ a'_i² = p³ n₀ S₀² W'²!
    --   Divide by p²: g'_i² + n₀ S₀ B'_i² + p S₀ a'_i² = p n₀ S₀² W'² — wait, compare with original (E)!!
    --   Original (E) for (A_new = p*a', B_new = B', G_new = p*g', W_new = W'):
    --     (p g')² + p S₀ ((p a')² + p n₀ B'²) = p³ n₀ S₀² W'²  <==>  g'² + p S₀ a'² + n₀ S₀ B'² = p n₀ S₀² W'²!
    --   AND Original (F): (p a'₀)² + (p a'₁)² + (p a'₂)² = p² n₀ S₀ W'² <==> a'₀² + a'₁² + a'₂² = n₀ S₀ W'²!
    --   EXACT MATCH!!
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

/-- **Theorem A2 (prime `p ≥ 5` with `3` non-square mod `p`, i.e. `p ≡ 5` or `7 (mod 12)`):**
If `n ≡ 3 (mod 4)` and `n = p^(2t+1) * n₀` with `p ∤ n₀` and `3 a² - b² ≡ 0 (mod p) → p ∣ a, b`,
then `ColsLe n (n - 3)`.  (Gives `ColsLe 35 32`, `ColsLe 155 152`, …) -/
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

/-- **Theorem A2 (prime `q ≡ 3 (mod 4)` dividing `n − 1` and dividing `S` to an odd power):**
Generalizes Theorem 1 (b)'s `n ≡ 19 (mod 24)` from `q = 3` to all primes `q ≡ 3 (mod 4)`,
completing the rational Hasse–Minkowski classification for all `n` (first new cases `n = 419, 507, 659, …`). -/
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

/-! ## Part 3: Rational descent for `n ≡ 1 (mod 4)`, `k = n − 3` with `3^(2t) ∥ n` (Theorem A3) -/

/-- **Theorem A3:** If `n ≡ 1 (mod 4)`, `n ≥ 5`, and `n = 3^(2t) * n₀` with `t ≥ 1` and `n₀ ≡ 2 (mod 3)`,
then `ColsLe n (n - 4)`.  (In particular `ColsLe 153 149`, beating Theorem 1 (b) by two columns.) -/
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

/-! ## Part 4: 3-adic integral complement obstruction for `k = n − 2` (Theorem B) -/

/-- **Theorem B (3-adic integral complement obstruction):**
Let `n ≥ 3` be odd with `n = 3^(2t) * n₀` (`t ≥ 1`, `3 ∤ n₀`).  Then `ColsLe n (n - 3)`.
Unlike Theorem 1 (b) and Theorem A, this uses **integrality** of the design matrix and rules out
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

/-! ## Part 5: Concrete corollaries (including `k*(33) ≤ 30`, `k*(35) ≤ 32`, `k*(51) ≤ 48`, `k*(153) ≤ 149`) -/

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

/-- `k*(9) ≤ 6` (by the 3-adic integral complement obstruction; Theorem 1 (b) gives 7). -/
theorem bound_9 : ColsLe 9 6 :=
  colsLe_three_adic_integral (n := 9) (t := 1) (n₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **`k*(33) ≤ 30`** (together with `designs/olh33_30.txt`, settles `k*(33) = 30`). -/
theorem bound_33 : ColsLe 33 30 :=
  colsLe_one_mod_four_three (n := 33) (t := 0) (n₀ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(35) ≤ 32` (Theorem 1 (b) gives 33). -/
theorem bound_35 : ColsLe 35 32 :=
  colsLe_three_mod_four_prime (n := 35) (p := 5) (t := 0) (n₀ := 7) (by norm_num)
    (by decide) (by norm_num) nsq_pos3_mod5 (by norm_num) (by norm_num)

/-- `k*(51) ≤ 48` (Theorem 1 (b) gives 49). -/
theorem bound_51 : ColsLe 51 48 :=
  colsLe_three_mod_four_three (n := 51) (t := 0) (n₀ := 17) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(81) ≤ 78` (3-adic integral complement obstruction; Theorem 1 (b) gives 79). -/
theorem bound_81 : ColsLe 81 78 :=
  colsLe_three_adic_integral (n := 81) (t := 2) (n₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(99) ≤ 96` (3-adic integral complement obstruction; Theorem 1 (b) gives 97). -/
theorem bound_99 : ColsLe 99 96 :=
  colsLe_three_adic_integral (n := 99) (t := 1) (n₀ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(105) ≤ 102` (Theorem 1 (b) gives 103). -/
theorem bound_105 : ColsLe 105 102 :=
  colsLe_one_mod_four_three (n := 105) (t := 0) (n₀ := 35) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(123) ≤ 120` (Theorem 1 (b) gives 121). -/
theorem bound_123 : ColsLe 123 120 :=
  colsLe_three_mod_four_three (n := 123) (t := 0) (n₀ := 41) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(145) ≤ 142` (Theorem 1 (b) gives 143). -/
theorem bound_145 : ColsLe 145 142 :=
  colsLe_one_mod_four_prime (n := 145) (p := 5) (t := 0) (n₀ := 29) (by norm_num) (by norm_num)
    (by decide) (by norm_num) nsq_neg3_mod5 (by norm_num) (by norm_num)

/-- **`k*(153) ≤ 149`** (beats Theorem 1 (b)'s bound of 151 by two columns). -/
theorem bound_153 : ColsLe 153 149 :=
  colsLe_one_mod_four_three_even (n := 153) (t := 1) (n₀ := 17) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `k*(155) ≤ 152` (Theorem 1 (b) gives 153). -/
theorem bound_155 : ColsLe 155 152 :=
  colsLe_three_mod_four_prime (n := 155) (p := 5) (t := 0) (n₀ := 31) (by norm_num)
    (by decide) (by norm_num) nsq_pos3_mod5 (by norm_num) (by norm_num)

/-- `k*(171) ≤ 168` (3-adic integral complement obstruction; Theorem 1 (b) gives 169). -/
theorem bound_171 : ColsLe 171 168 :=
  colsLe_three_adic_integral (n := 171) (t := 1) (n₀ := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(177) ≤ 174` (Theorem 1 (b) gives 175). -/
theorem bound_177 : ColsLe 177 174 :=
  colsLe_one_mod_four_three (n := 177) (t := 0) (n₀ := 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `k*(195) ≤ 192` (Theorem 1 (b) gives 193). -/
theorem bound_195 : ColsLe 195 192 :=
  colsLe_three_mod_four_three (n := 195) (t := 0) (n₀ := 65) (by norm_num) (by norm_num) (by norm_num)

/-- **`k*(369) ≤ 365`** (first run size where Theorem A3 beats BOTH Theorem 1 (b) and
`Remarks.prime_divisor_bound` by two columns; `369 + 1 = 2 · 5 · 37` has no prime `≡ 3 (mod 4)`). -/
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
