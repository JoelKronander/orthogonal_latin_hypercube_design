import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Basic
import Theorem2.Proposition1

/-!
# Grid designs (the remark of Section 4.1 of the paper)

A design of Proposition 1 with `n` runs is a *grid design* if `a_t + i b_t = (e + g i)(x_t + i y_t)` for
integers `e`, `g` with `e² + g² = 2 (n + 1)` and integer sequences `x`, `y`, that is,
`a_t = e x_t - g y_t` and `b_t = g x_t + e y_t`.

* `grid_paf`: `P_a(s) + P_b(s) = (e² + g²) (P_x(s) + P_y(s))`.
* `grid_congr`: if `I² ≡ -1` and `g ≡ I e` modulo `p`, then `b_t ≡ I a_t` modulo `p`.
* `grid_columns`: if `b_t ≡ I a_t` for every `t` and the border has `W ≡ I V`, then in the design of
  Proposition 1 every entry of column `q + l` is congruent to `I` times the entry of column `l` in the
  same run.
* `grid_distance`: two such pairs of entries with even differences are at squared distance at least `4 p`.
* `levels_mod_inj`: two levels of a design with `n` runs that are congruent modulo `n + 1` are equal.
-/

namespace OLHCirc

open OLH

/-- The equations of Proposition 1 for a grid design: the sum of the two autocorrelations of `a` and `b`
is `e² + g²` times that of `x` and `y`. -/
theorem grid_paf (q : ℕ) (e g : ℤ) (x y a b : ℕ → ℤ)
    (ha : ∀ t, a t = e * x t - g * y t) (hb : ∀ t, b t = g * x t + e * y t) (s : ℕ) :
    pcc q a a s + pcc q b b s = (e * e + g * g) * (pcc q x x s + pcc q y y s) := by
  unfold pcc
  generalize List.range q = L
  induction L with
  | nil => simp
  | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ha t, ha ((t + s) % q), hb t, hb ((t + s) % q)]
      linear_combination ih

/-- If `I² ≡ -1` and `g ≡ I e` modulo `p`, then `g x + e y ≡ I (e x - g y)` modulo `p`. -/
theorem grid_congr {p I e g : ℤ} (hI : p ∣ I * I + 1) (hg : p ∣ g - I * e) (x y : ℤ) :
    p ∣ (g * x + e * y) - I * (e * x - g * y) := by
  have h : (g * x + e * y) - I * (e * x - g * y) =
      (g - I * e) * (x + I * y) + (I * I + 1) * (e * y) := by ring
  rw [h]
  exact dvd_add (Dvd.dvd.mul_right hg _) (Dvd.dvd.mul_right hI _)

/-- In a design of Proposition 1 with `b_t ≡ I a_t` and `W_r ≡ I V_r` modulo `p`, where `I² ≡ -1`,
every entry of column `q + l` is congruent to `I` times the entry of column `l` in the same run. -/
theorem grid_columns (q f : ℕ) (a b V W : ℕ → ℤ) {p I : ℤ} (hI : p ∣ I * I + 1)
    (hab : ∀ t, p ∣ b t - I * a t) (hVW : ∀ r, p ∣ W r - I * V r) {l : ℕ} (hl : l < q) :
    ∀ z ∈ List.zip (col (tcb q f a b V W) l) (col (tcb q f a b V W) (q + l)),
      p ∣ z.2 - I * z.1 := by
  rw [col_tcb_left q f a b V W hl, col_tcb_right q f a b V W hl]
  rw [List.zip_append (by simp), List.zip_append (by simp), List.zip_map', List.zip_map',
    List.zip_map']
  intro z hz
  simp only [List.mem_append, List.mem_map] at hz
  rcases hz with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨r, _, rfl⟩
  · exact hab _
  · have h := hab ((i + (q - l)) % q)
    have e1 : a ((i + (q - l)) % q) - I * (-b ((i + (q - l)) % q)) =
        I * (b ((i + (q - l)) % q) - I * a ((i + (q - l)) % q)) +
          (I * I + 1) * a ((i + (q - l)) % q) := by ring
    show p ∣ a ((i + (q - l)) % q) - I * (-b ((i + (q - l)) % q))
    rw [e1]
    exact dvd_add (Dvd.dvd.mul_left h _) (Dvd.dvd.mul_right hI _)
  · exact hVW r

/-- Two points `(x, y)` and `(x', y')` with `y ≡ I x` and `y' ≡ I x'` modulo an odd `p`, where
`I² ≡ -1`, with even differences and `x ≠ x'`, are at squared distance at least `4 p`. -/
theorem grid_distance {p I x x' y y' : ℤ} (hp : 0 < p) (hodd : p % 2 = 1) (hI : p ∣ I * I + 1)
    (hy : p ∣ y - I * x) (hy' : p ∣ y' - I * x') (hx2 : 2 ∣ x - x') (hy2 : 2 ∣ y - y')
    (hne : x ≠ x') :
    4 * p ≤ (x - x') * (x - x') + (y - y') * (y - y') := by
  obtain ⟨m, hm⟩ := hI
  obtain ⟨k, hk⟩ := Dvd.dvd.sub hy hy'
  obtain ⟨c, hc⟩ := hx2
  obtain ⟨d, hd⟩ := hy2
  have hdy : y - y' = I * (x - x') + p * k := by linarith
  have h1 : 4 * (c * c + d * d) =
      p * ((x - x') * (x - x') * m + 2 * I * (x - x') * k + p * k * k) := by
    have h0 : (x - x') * (x - x') + (y - y') * (y - y') =
        p * ((x - x') * (x - x') * m + 2 * I * (x - x') * k + p * k * k) := by
      rw [hdy]
      linear_combination ((x - x') * (x - x')) * hm
    rw [← h0, hc, hd]
    ring
  have hcop : IsCoprime p 4 := by
    have hw : p = 2 * (p / 2) + 1 := by omega
    refine ⟨p, -(p / 2 * (p / 2) + p / 2), ?_⟩
    generalize p / 2 = w at hw
    subst hw
    ring
  have hdiv : p ∣ c * c + d * d :=
    hcop.dvd_of_dvd_mul_left (Dvd.intro _ h1.symm)
  obtain ⟨j, hj⟩ := hdiv
  have hc0 : c ≠ 0 := by
    intro h0
    apply hne
    have : x - x' = 0 := by rw [hc, h0]; ring
    linarith
  have hpos : 0 < c * c + d * d := by
    have := mul_self_pos.mpr hc0
    have := mul_self_nonneg d
    linarith
  have hj1 : 1 ≤ j := by
    by_contra hcon
    have hj0 : j ≤ 0 := by omega
    have : p * j ≤ 0 := by nlinarith
    linarith
  have hfin : (x - x') * (x - x') + (y - y') * (y - y') = 4 * (p * j) := by
    rw [← hj, hc, hd]
    ring
  rw [hfin]
  nlinarith

/-- The `n` levels are different modulo `n + 1`: two odd numbers of absolute value below an even `n`
that are congruent modulo `n + 1` are equal. -/
theorem levels_mod_inj {n : ℕ} {x y : ℤ} (hn : n % 2 = 0) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxl : -(n : ℤ) < x) (hxu : x < n) (hyl : -(n : ℤ) < y) (hyu : y < n)
    (h : ((n : ℤ) + 1) ∣ x - y) : x = y := by
  obtain ⟨k, hk⟩ := h
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h1 : k < 2 := by
    by_contra hc
    have hc' : 2 ≤ k := by omega
    nlinarith
  have h2 : -2 < k := by
    by_contra hc
    have hc' : k ≤ -2 := by omega
    nlinarith
  have h3 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases h3 with rfl | rfl | rfl <;> omega

end OLHCirc
