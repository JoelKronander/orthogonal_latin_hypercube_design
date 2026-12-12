import Theorem1.Completion

/-!
# The equations of the completion lemma for odd `n`

For odd `n` the completion lemma (`Theorem1/Completion.lean`) leaves `r = 1` or `r = 3` coordinates
over.  Here its conclusion is written with integers, by clearing denominators.  The first two are the
equation of Section 3 for odd run sizes; the other two are used for the table of `OddBounds.lean`:

* `rep_two_cols`: `n ≡ 1 (mod 4)` and `n − 2` columns, `n = t² + S x²`, as `Y² + S X² = n W²`;
* `rep_three_cols`: `n ≡ 1 (mod 4)` and `n − 3` columns, `n = t² + S (x² + y²)`, as
  `Y² + S (X₁² + X₂²) = n W²`;
* `rep_three_squares`: `n ≡ 3 (mod 4)` and `n − 3` columns, `n = x² + y² + z²`, as
  `X² + Y² + Z² = n w²`;
* `orth_pair`: `n ≡ 3 (mod 4)` and `n − 2` columns, two orthogonal vectors `g` and `g'` of `ℚ³` with
  `g · g = n` and `g' · g' = S`, as integer vectors with squared lengths `n W²` and `S W²`.

`orth_pair_three` is `orth_pair` with the vector product of the two vectors in the place of the
first; `TighterBounds.lean` uses this form.
-/

open Finset

namespace OLHCancel

open OLHDist

/-- A rational number times a multiple of its denominator is an integer. -/
theorem exists_int_mul (r : ℚ) (D : ℤ) (h : (r.den : ℤ) ∣ D) : ∃ z : ℤ, (z : ℚ) = r * D := by
  obtain ⟨e, he⟩ := h
  refine ⟨r.num * e, ?_⟩
  have h1 := Rat.mul_den_eq_num r
  rw [he]
  push_cast
  rw [← h1]
  ring

theorem wdot_one_two (c : ℚ) (x y : ℕ → ℚ) : wdot c 1 2 x y = c * (x 0 * y 0) + x 1 * y 1 := by
  simp [wdot, sum_range_succ]

theorem wdot_one_three (c : ℚ) (x y : ℕ → ℚ) :
    wdot c 1 3 x y = c * (x 0 * y 0) + x 1 * y 1 + x 2 * y 2 := by
  simp [wdot, sum_range_succ]

theorem wdot_three_three (c : ℚ) (x y : ℕ → ℚ) :
    wdot c 3 3 x y = c * (x 0 * y 0) + c * (x 1 * y 1) + c * (x 2 * y 2) := by
  simp [wdot, sum_range_succ]

/-- **The equation for `n ≡ 1 (mod 4)` and `n − 2` columns.**  A design with `n ≡ 1 (mod 4)` runs and
`n − 2` columns gives integers `X`, `Y` and `W ≠ 0` with `Y² + S X² = n W²`. -/
theorem rep_two_cols {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ X Y W : ℤ, W ≠ 0 ∧ Y * Y + colN n * (X * X) = (n : ℤ) * (W * W) := by
  obtain ⟨M, hM⟩ : ∃ M, n = 4 * M + 1 := ⟨n / 4, by omega⟩
  have hSpos : (0 : ℤ) < colN n := colN_pos n (by omega)
  obtain ⟨c, hc⟩ := completion (k := n - 2) (by omega) hM (by omega) h
  have e : 1 + 4 * M - (n - 2) = 2 := by omega
  rw [e, wdot_one_two] at hc
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = ((colN n : ℤ) : ℚ) * c 0 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = c 1 := ⟨_, rfl⟩
  have hkey : y * y + ((colN n : ℤ) : ℚ) * (x * x)
      = ((colN n : ℤ) : ℚ) * ((colN n : ℤ) : ℚ) * (n : ℚ) := by
    rw [hy, hx]
    linear_combination ((colN n : ℤ) : ℚ) * hc
  have d1 := Rat.mul_den_eq_num y
  have d2 := Rat.mul_den_eq_num x
  have hQ : ((y.num * (x.den : ℤ) * (y.num * (x.den : ℤ))
        + colN n * (x.num * (y.den : ℤ) * (x.num * (y.den : ℤ))) : ℤ) : ℚ)
      = (((n : ℤ) * (colN n * (y.den : ℤ) * (x.den : ℤ) * (colN n * (y.den : ℤ) * (x.den : ℤ))) : ℤ) : ℚ) := by
    push_cast; rw [← d1, ← d2]
    linear_combination ((y.den : ℚ) * (x.den : ℚ)) ^ 2 * hkey
  refine ⟨x.num * (y.den : ℤ), y.num * (x.den : ℤ), colN n * (y.den : ℤ) * (x.den : ℤ), ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero hSpos.ne' (by exact_mod_cast y.den_ne_zero))
      (by exact_mod_cast x.den_ne_zero)
  · exact (Int.cast_inj (α := ℚ)).mp hQ

/-- **The equation for `n ≡ 1 (mod 4)` and `n − 3` columns.**  A design with `n ≡ 1 (mod 4)` runs and
`n − 3` columns gives integers with `Y² + S (X₁² + X₂²) = n W²` and `W ≠ 0`. -/
theorem rep_three_cols {n : ℕ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 3) rows) :
    ∃ X1 X2 Y W : ℤ, W ≠ 0 ∧ Y * Y + colN n * (X1 * X1 + X2 * X2) = (n : ℤ) * (W * W) := by
  obtain ⟨M, hM⟩ : ∃ M, n = 4 * M + 1 := ⟨n / 4, by omega⟩
  have hSpos : (0 : ℤ) < colN n := colN_pos n (by omega)
  obtain ⟨c, hc⟩ := completion (k := n - 3) (by omega) hM (by omega) h
  have e : 1 + 4 * M - (n - 3) = 3 := by omega
  rw [e, wdot_one_three] at hc
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = ((colN n : ℤ) : ℚ) * c 0 := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x : ℚ, x = c 1 := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x : ℚ, x = c 2 := ⟨_, rfl⟩
  have hkey : y * y + ((colN n : ℤ) : ℚ) * (x0 * x0 + x1 * x1)
      = ((colN n : ℤ) : ℚ) * ((colN n : ℤ) : ℚ) * (n : ℚ) := by
    rw [hy, hx0, hx1]
    linear_combination ((colN n : ℤ) : ℚ) * hc
  have d0 := Rat.mul_den_eq_num y
  have d1 := Rat.mul_den_eq_num x0
  have d2 := Rat.mul_den_eq_num x1
  refine ⟨x0.num * (y.den : ℤ) * (x1.den : ℤ), x1.num * (y.den : ℤ) * (x0.den : ℤ),
    y.num * (x0.den : ℤ) * (x1.den : ℤ), colN n * (y.den : ℤ) * (x0.den : ℤ) * (x1.den : ℤ), ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hSpos.ne' (by exact_mod_cast y.den_ne_zero))
      (by exact_mod_cast x0.den_ne_zero)) (by exact_mod_cast x1.den_ne_zero)
  · have hQ : (((y.num * (x0.den : ℤ) * (x1.den : ℤ)) * (y.num * (x0.den : ℤ) * (x1.den : ℤ))
          + colN n * ((x0.num * (y.den : ℤ) * (x1.den : ℤ)) * (x0.num * (y.den : ℤ) * (x1.den : ℤ))
            + (x1.num * (y.den : ℤ) * (x0.den : ℤ)) * (x1.num * (y.den : ℤ) * (x0.den : ℤ))) : ℤ) : ℚ)
        = (((n : ℤ) * ((colN n * (y.den : ℤ) * (x0.den : ℤ) * (x1.den : ℤ))
            * (colN n * (y.den : ℤ) * (x0.den : ℤ) * (x1.den : ℤ))) : ℤ) : ℚ) := by
      push_cast
      rw [← d0, ← d1, ← d2]
      linear_combination ((y.den : ℚ) * (x0.den : ℚ) * (x1.den : ℚ)) ^ 2 * hkey
    exact (Int.cast_inj (α := ℚ)).mp hQ

/-- **The equation for `n ≡ 3 (mod 4)` and `n − 3` columns.**  A design with `n ≡ 3 (mod 4)` runs and
`n − 3` columns gives integers with `X² + Y² + Z² = n w²` and `w ≠ 0`. -/
theorem rep_three_squares {n : ℕ} (h4 : n % 4 = 3) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 3) rows) :
    ∃ X Y Z w : ℤ, w ≠ 0 ∧ X * X + Y * Y + Z * Z = (n : ℤ) * (w * w) := by
  obtain ⟨M, hM⟩ : ∃ M, n = 4 * M + 3 := ⟨n / 4, by omega⟩
  have hSpos : (0 : ℤ) < colN n := colN_pos n (by omega)
  have hS0 : ((colN n : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hSpos.ne'
  obtain ⟨c, hc⟩ := completion (k := n - 3) (by omega) hM (by omega) h
  have e : 3 + 4 * M - (n - 3) = 3 := by omega
  rw [e, wdot_three_three] at hc
  have hkey : c 0 * c 0 + c 1 * c 1 + c 2 * c 2 = (n : ℚ) := by
    apply mul_left_cancel₀ hS0
    linear_combination hc
  have d0 := Rat.mul_den_eq_num (c 0)
  have d1 := Rat.mul_den_eq_num (c 1)
  have d2 := Rat.mul_den_eq_num (c 2)
  have hd : ∀ r : ℚ, (r.den : ℤ) ≠ 0 := fun r => by exact_mod_cast r.den_ne_zero
  refine ⟨(c 0).num * ((c 1).den : ℤ) * ((c 2).den : ℤ), (c 1).num * ((c 0).den : ℤ) * ((c 2).den : ℤ),
    (c 2).num * ((c 0).den : ℤ) * ((c 1).den : ℤ), ((c 0).den : ℤ) * ((c 1).den : ℤ) * ((c 2).den : ℤ),
    mul_ne_zero (mul_ne_zero (hd _) (hd _)) (hd _), ?_⟩
  apply (Int.cast_inj (α := ℚ)).mp
  push_cast
  rw [← d0, ← d1, ← d2]
  linear_combination (((c 0).den : ℚ) * ((c 1).den : ℚ) * ((c 2).den : ℚ)) ^ 2 * hkey

/-- **The two vectors for `n ≡ 3 (mod 4)` and `n − 2` columns.**  A design with `n ≡ 3 (mod 4)` runs and
`n − 2` columns gives two orthogonal integer vectors `G` and `H` with three coordinates and squared
lengths `n W²` and `S W²`, with `W ≠ 0`. -/
theorem orth_pair {n : ℕ} (h4 : n % 4 = 3) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ G0 G1 G2 H0 H1 H2 W : ℤ, W ≠ 0 ∧
      G0 * G0 + G1 * G1 + G2 * G2 = (n : ℤ) * (W * W) ∧
      H0 * H0 + H1 * H1 + H2 * H2 = colN n * (W * W) ∧
      G0 * H0 + G1 * H1 + G2 * H2 = 0 := by
  obtain ⟨M, hM⟩ : ∃ M, n = 4 * M + 3 := ⟨n / 4, by omega⟩
  have e : n - 2 = 4 * M + 1 := by omega
  rw [e] at h
  obtain ⟨g, g', hg, hg', hgg'⟩ := completion_pair (by omega) hM h
  rw [dot_three] at hg hg' hgg'
  have hd : ∀ r : ℚ, (r.den : ℤ) ≠ 0 := fun r => by exact_mod_cast r.den_ne_zero
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = ((g 0).den : ℤ) * ((g 1).den : ℤ) * ((g 2).den : ℤ)
      * (((g' 0).den : ℤ) * ((g' 1).den : ℤ) * ((g' 2).den : ℤ)) := ⟨_, rfl⟩
  have hW0 : W ≠ 0 := by
    rw [hW]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hd _) (hd _)) (hd _))
      (mul_ne_zero (mul_ne_zero (hd _) (hd _)) (hd _))
  obtain ⟨G0, hG0⟩ := exists_int_mul (g 0) W (by
    rw [hW]; exact Dvd.intro (((g 1).den : ℤ) * ((g 2).den : ℤ)
      * (((g' 0).den : ℤ) * ((g' 1).den : ℤ) * ((g' 2).den : ℤ))) (by ring))
  obtain ⟨G1, hG1⟩ := exists_int_mul (g 1) W (by
    rw [hW]; exact Dvd.intro (((g 0).den : ℤ) * ((g 2).den : ℤ)
      * (((g' 0).den : ℤ) * ((g' 1).den : ℤ) * ((g' 2).den : ℤ))) (by ring))
  obtain ⟨G2, hG2⟩ := exists_int_mul (g 2) W (by
    rw [hW]; exact Dvd.intro (((g 0).den : ℤ) * ((g 1).den : ℤ)
      * (((g' 0).den : ℤ) * ((g' 1).den : ℤ) * ((g' 2).den : ℤ))) (by ring))
  obtain ⟨H0, hH0⟩ := exists_int_mul (g' 0) W (by
    rw [hW]; exact Dvd.intro (((g 0).den : ℤ) * ((g 1).den : ℤ) * ((g 2).den : ℤ)
      * (((g' 1).den : ℤ) * ((g' 2).den : ℤ))) (by ring))
  obtain ⟨H1, hH1⟩ := exists_int_mul (g' 1) W (by
    rw [hW]; exact Dvd.intro (((g 0).den : ℤ) * ((g 1).den : ℤ) * ((g 2).den : ℤ)
      * (((g' 0).den : ℤ) * ((g' 2).den : ℤ))) (by ring))
  obtain ⟨H2, hH2⟩ := exists_int_mul (g' 2) W (by
    rw [hW]; exact Dvd.intro (((g 0).den : ℤ) * ((g 1).den : ℤ) * ((g 2).den : ℤ)
      * (((g' 0).den : ℤ) * ((g' 1).den : ℤ))) (by ring))
  refine ⟨G0, G1, G2, H0, H1, H2, W, hW0, ?_, ?_, ?_⟩
  · apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    rw [hG0, hG1, hG2]
    linear_combination ((W : ℚ) * (W : ℚ)) * hg
  · apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    rw [hH0, hH1, hH2]
    linear_combination ((W : ℚ) * (W : ℚ)) * hg'
  · apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    rw [hG0, hG1, hG2, hH0, hH1, hH2]
    linear_combination ((W : ℚ) * (W : ℚ)) * hgg'

/-- `orth_pair` with the vector product `A = G × H` in the place of `G`: two orthogonal integer
vectors with squared lengths `S n W²` and `S W²`, with `W ≠ 0`. -/
theorem orth_pair_three {n : ℕ} (h4 : n % 4 = 3) (rows : List (List ℤ))
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ A0 A1 A2 B0 B1 B2 W : ℤ, W ≠ 0 ∧
      A0 * A0 + A1 * A1 + A2 * A2 = colN n * (n : ℤ) * (W * W) ∧
      B0 * B0 + B1 * B1 + B2 * B2 = colN n * (W * W) ∧
      A0 * B0 + A1 * B1 + A2 * B2 = 0 := by
  obtain ⟨G0, G1, G2, H0, H1, H2, W, hW, hG, hH, hGH⟩ := orth_pair h4 rows h
  refine ⟨G1 * H2 - G2 * H1, G2 * H0 - G0 * H2, G0 * H1 - G1 * H0, W * H0, W * H1, W * H2, W * W,
    mul_ne_zero hW hW, ?_, ?_, ?_⟩
  · linear_combination (H0 * H0 + H1 * H1 + H2 * H2) * hG + (n : ℤ) * (W * W) * hH
      - (G0 * H0 + G1 * H1 + G2 * H2) * hGH
  · linear_combination (W * W) * hH
  · ring

end OLHCancel
