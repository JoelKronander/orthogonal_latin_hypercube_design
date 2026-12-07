import Mathlib.Tactic.IntervalCases
import Theorem1.ThreeSquares

/-!
# Theorem 1 (b) for `n ≡ 5 (mod 8)`, and the equation for every `n ≡ 1 (mod 4)`

`rep_two_cols`: a design with `n ≡ 1 (mod 4)` runs and `n − 2` columns gives integers with
`Y² + S X² = n W²` and `W ≠ 0`.  `no_olh_five_mod_eight_two`: for `n ≡ 5 (mod 8)` the equation has no
solution.
-/

open Finset

namespace OLHCancel

open OLHDist

theorem dot_five (x y : ℕ → ℚ) :
    dot 5 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 := by
  unfold dot
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
    zero_add]

/-- A reflection that takes `u` to `±c` when both have the same squared length `N ≠ 0`; it keeps all
inner products and fixes every vector that is orthogonal to `u` and to `c`. -/
theorem align (m : ℕ) (u c : ℕ → ℚ) (N : ℚ) (hN : N ≠ 0) (hu : dot m u u = N) (hc : dot m c c = N) :
    ∃ (τ : (ℕ → ℚ) → (ℕ → ℚ)) (ε : ℚ), ε ≠ 0 ∧
      (∀ x y, dot m (τ x) (τ y) = dot m x y) ∧ (τ u = fun t => ε * c t) ∧
      (∀ z, dot m z u = 0 → dot m z c = 0 → τ z = z) := by
  obtain ⟨ε, hεε, hne⟩ : ∃ ε : ℚ, ε * ε = 1 ∧ N - ε * dot m u c ≠ 0 := by
    by_cases h : dot m u c = N
    · refine ⟨-1, by norm_num, ?_⟩
      rw [h]; intro h0; apply hN; linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro h0; apply h; linarith
  have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hεε; norm_num at hεε
  obtain ⟨d, hdt⟩ : ∃ d : ℕ → ℚ, ∀ t, d t = u t - ε * c t := ⟨fun t => u t - ε * c t, fun _ => rfl⟩
  have hzd : ∀ z : ℕ → ℚ, dot m z d = dot m z u - ε * dot m z c := by
    intro z
    unfold dot
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun t _ => by rw [hdt t]; ring)
  have hdd : dot m d d = 2 * (N - ε * dot m u c) := by
    have e : dot m d d = dot m u u - 2 * ε * dot m u c + ε * ε * dot m c c := by
      unfold dot
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun t _ => by rw [hdt t]; ring)
    rw [e, hu, hc, hεε]; ring
  have hud : dot m u d = N - ε * dot m u c := by rw [hzd u, hu]
  have hdd0 : dot m d d ≠ 0 := by rw [hdd]; exact mul_ne_zero (by norm_num) hne
  refine ⟨refl m d, ε, hε0, fun x y => dot_refl m d x y hdd0, ?_, ?_⟩
  · funext t
    have e1 : 2 * (N - ε * dot m u c) / (2 * (N - ε * dot m u c)) = 1 :=
      div_self (mul_ne_zero (by norm_num) hne)
    unfold refl
    rw [hud, hdd, e1, hdt t]
    ring
  · intro z hzu hzc
    funext t
    unfold refl
    rw [hzd z, hzu, hzc]
    simp

/-- For `n ≡ 5 (mod 8)` and `S ≡ 8 (mod 16)` the equation `y² + S x² = n w²` has no integer solution
with `w ≠ 0`. -/
theorem no_rep_five {n S : ℤ} (hn : n % 8 = 5) (hS : S % 16 = 8) :
    ∀ (m : ℕ) (X Y W : ℤ), W.natAbs = m → W ≠ 0 → Y * Y + S * (X * X) = n * (W * W) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X Y W hm hW h
    obtain ⟨σ, rfl⟩ : ∃ σ, S = 16 * σ + 8 := ⟨S / 16, by omega⟩
    have hY := sq_mod_eight Y
    by_cases hodd : W % 2 = 1
    · have h1 := sq_mod_eight_odd W hodd
      have h2 : n * (W * W) % 8 = 5 := by rw [Int.mul_emod, hn, h1]; norm_num
      have e8 : (16 * σ + 8) * (X * X) = 8 * ((2 * σ + 1) * (X * X)) := by ring
      rw [← h, e8] at h2
      omega
    · obtain ⟨W', rfl⟩ : ∃ W', W = 2 * W' := ⟨W / 2, by omega⟩
      have e4 : n * (2 * W' * (2 * W')) = 4 * (n * (W' * W')) := by ring
      have e8 : (16 * σ + 8) * (X * X) = 4 * ((4 * σ + 2) * (X * X)) := by ring
      have hY4 := sq_mod_four Y
      rw [e4, e8] at h
      obtain ⟨Y', rfl⟩ : ∃ Y', Y = 2 * Y' := ⟨Y / 2, by omega⟩
      have h' : Y' * Y' + (4 * σ + 2) * (X * X) = n * (W' * W') := by
        have e5 : 4 * (Y' * Y' + (4 * σ + 2) * (X * X)) = 4 * (n * (W' * W')) := by
          linear_combination h
        linarith
      have hW' : W' ≠ 0 := by rintro rfl; exact hW (by norm_num)
      have hlt : W'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        have hpos := Int.natAbs_pos.mpr hW'
        rw [h2]; omega
      by_cases hXodd : X % 2 = 1
      · have hX1 := sq_mod_eight_odd X hXodd
        have hY' := sq_mod_eight Y'
        have hW8 := sq_mod_eight W'
        have hσ : (4 * σ + 2) % 8 = 2 ∨ (4 * σ + 2) % 8 = 6 := by omega
        have hP : (4 * σ + 2) * (X * X) % 8 = 2 ∨ (4 * σ + 2) * (X * X) % 8 = 6 := by
          rcases hσ with e | e <;> rw [Int.mul_emod, e, hX1] <;> norm_num
        have hQ : n * (W' * W') % 8 = 0 ∨ n * (W' * W') % 8 = 5 ∨ n * (W' * W') % 8 = 4 := by
          rcases hW8 with e | e | e <;> rw [Int.mul_emod, hn, e] <;> norm_num
        rw [← h'] at hQ
        omega
      · obtain ⟨X', rfl⟩ : ∃ X', X = 2 * X' := ⟨X / 2, by omega⟩
        have h'' : Y' * Y' + (16 * σ + 8) * (X' * X') = n * (W' * W') := by linear_combination h'
        exact ih _ hlt X' Y' W' rfl hW' h''

/-- **The equation for `n ≡ 1 (mod 4)` and `n − 2` columns.**  A design with `n ≡ 1 (mod 4)` runs and `n − 2`
columns gives integers `X`, `Y` and `W ≠ 0` with `Y² + S X² = n W²`.  Theorem 1 (b) reads this equation
modulo 8 (`no_olh_five_mod_eight_two` below) and modulo a prime that divides `n`
(`Theorem1/PrimeDividesN.lean`). -/
theorem rep_two_cols {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 2) rows) :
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

/-- **Theorem 1 (b), the class `n ≡ 5 (mod 8)`.**  No orthogonal Latin hypercube has `n` runs and `n − 2`
columns. -/
theorem no_olh_five_mod_eight_two {n : ℕ} (h8 : n % 8 = 5) (rows : List (List ℤ)) :
    ¬ OLH.IsOLH n (n - 2) rows := by
  intro h
  obtain ⟨X, Y, W, hW, hZ⟩ := rep_two_cols (by omega) (by omega) rows h
  have hS16 : colN n % 16 = 8 := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (n : ℤ) = 8 * t + 5 := ⟨(n : ℤ) / 8, by omega⟩
    have h3 := three_colN n
    rw [ht] at h3
    have e : 3 * colN n = 512 * (t * (t * t)) + 960 * (t * t) + 592 * t + 120 := by rw [h3]; ring
    omega
  exact no_rep_five (n := (n : ℤ)) (S := colN n) (by omega) hS16 _ X Y W rfl hW hZ

end OLHCancel
