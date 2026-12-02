import Theorem1
import Theorem2.Proposition1
import Theorem2.Grid

/-!
# Theorem 2 (exact values from circulant blocks) and Propositions 1 and 2

**Theorem 2.** `k*(16) = 14`, `k*(28) = 26`, `k*(29) = 26`, `k*(40) = 38` and `k*(52) = 50`.

Lean has the upper bounds, which are those of Theorem 1 (`theorem2_upper`), and Proposition 1, the
construction from two circulant blocks with a border.  The five designs are tables: they are the files
`olh16_14.txt`, `olh28_26.txt`, `olh29_26.txt`, `olh40_38.txt` and `olh52_50.txt` in `../designs`, and
the program `check_designs.py` there checks each against the definition with exact integer arithmetic
and rebuilds it from its sequences by the formulas of Proposition 1.

**Proposition 2 (grid designs)** is stated in four parts: the equation of (a), and for (b) the
congruence between the sequences, the congruence between the columns `j` and `q + j` of the array, and
the distance in these two columns.  That the designs with 16, 28 and 40 runs are grid designs is
checked by the program `programs/two_circulant/grid_family.py`.
-/

namespace OLH

open OLHCirc

/-- **Proposition 1.**  `tcb q f a b V W` is the matrix with the rows `(A, B)`, `(−Bᵀ, Aᵀ)` and the
`f` border rows, where `A` and `B` are the circulant matrices with first rows `a` and `b`; `pcc q a a s`
is the periodic autocorrelation `P_a(s)`.  The hypotheses are conditions (i), (ii) and (iii). -/
theorem proposition1 (q f : ℕ) (a b V W : ℕ → ℤ)
    (h1 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range f).map V).Perm (levels (q + q + f)))
    (h1' : ((List.range q).map a ++ (List.range q).map b ++
      (List.range f).map W).Perm (levels (q + q + f)))
    (h2 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s = -((List.range f).map (fun r => V r * V r)).sum)
    (h3 : ((List.range f).map (fun r => V r * W r)).sum = 0) :
    IsOLH (q + q + f) (q + q) (tcb q f a b V W) :=
  two_circulant q f a b V W h1 h1' h2 h3

/-- **Proposition 2 (a).**  The equations: if `a_t + i b_t = (e + g i)(x_t + i y_t)` for every `t`, the sum of the
autocorrelations of `a` and `b` is `e² + g²` times that of `x` and `y`. -/
theorem proposition2_equations (q : ℕ) (e g : ℤ) (x y a b : ℕ → ℤ)
    (ha : ∀ t, a t = e * x t - g * y t) (hb : ∀ t, b t = g * x t + e * y t) (s : ℕ) :
    pcc q a a s + pcc q b b s = (e * e + g * g) * (pcc q x x s + pcc q y y s) :=
  grid_paf q e g x y a b ha hb s

/-- **Proposition 2 (b), the sequences.**  If `I² ≡ -1` and `g ≡ I e` modulo `p`, then `b_t ≡ I a_t` modulo `p`. -/
theorem proposition2_congruence {p I e g : ℤ} (hI : p ∣ I * I + 1) (hg : p ∣ g - I * e) (x y : ℤ) :
    p ∣ (g * x + e * y) - I * (e * x - g * y) :=
  grid_congr hI hg x y

/-- **Proposition 2 (b), the columns.**  if `b_t ≡ I a_t` for every `t` and the border has `W_r ≡ I V_r`, then in
the design of Proposition 1 every entry of column `q + l` is congruent to `I` times the entry of
column `l` in the same run. -/
theorem proposition2_columns (q f : ℕ) (a b V W : ℕ → ℤ) {p I : ℤ} (hI : p ∣ I * I + 1)
    (hab : ∀ t, p ∣ b t - I * a t) (hVW : ∀ r, p ∣ W r - I * V r) {l : ℕ} (hl : l < q) :
    ∀ z ∈ List.zip (col (tcb q f a b V W) l) (col (tcb q f a b V W) (q + l)),
      p ∣ z.2 - I * z.1 :=
  grid_columns q f a b V W hI hab hVW hl

/-- **Proposition 2 (b), the distance.**  two runs with the entries `(x, y)` and `(x', y')` in the columns `l` and
`q + l` are at squared distance at least `4 p` in these two columns. -/
theorem proposition2_distance {p I x x' y y' : ℤ} (hp : 0 < p) (hodd : p % 2 = 1)
    (hI : p ∣ I * I + 1) (hy : p ∣ y - I * x) (hy' : p ∣ y' - I * x') (hx2 : 2 ∣ x - x')
    (hy2 : 2 ∣ y - y') (hne : x ≠ x') :
    4 * p ≤ (x - x') * (x - x') + (y - y') * (y - y') :=
  grid_distance hp hodd hI hy hy' hx2 hy2 hne

/-- **Theorem 2, the upper bounds.**  `k*(16) ≤ 14`, `k*(28) ≤ 26`, `k*(29) ≤ 26`, `k*(40) ≤ 38` and
`k*(52) ≤ 50`.  The designs that attain them are checked by a program (`../designs/check_designs.py`). -/
theorem theorem2_upper : ColsLe 16 14 ∧ ColsLe 28 26 ∧ ColsLe 29 26 ∧ ColsLe 40 38 ∧ ColsLe 52 50 :=
  ⟨theorem1_a (n := 16) (by norm_num) (by norm_num),
   theorem1_a (n := 28) (by norm_num) (by norm_num),
   (theorem1_b (n := 29) (by norm_num)).2.1 (Or.inl (by norm_num)),
   theorem1_a (n := 40) (by norm_num) (by norm_num),
   theorem1_a (n := 52) (by norm_num) (by norm_num)⟩

end OLH
