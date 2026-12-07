import Remarks.Border
import Theorem1
import Theorem3
import Remarks.UpTo400
import Theorem1.Criterion
import Theorem2.Grid
import Theorem5.Rule
import Theorem5.Border

/-!
# The other statements of the paper that are checked

Statements that the paper makes outside its theorems, in the order of the paper.  The remark on the
multiples of 4 up to 400 (Section 3) is in `Remarks/UpTo400.lean` (`allowed400_eq`,
`allowed400_sum_of_two_squares`, `no_olh_upto_400`).

Statements about single designs, which are finite computations, are not here: the second-order
correlations of Section 4.1 and the distances between the runs of the designs of Section 5 are checked
by the programs `second_order.py` and `distances.py` in `../programs`, with exact integer arithmetic.
-/

namespace OLH

open OLHForms OLHDist OLHCirc

/-! ## Section 3: remarks on Theorem 1 -/

/-- **The general form behind the classes modulo 24 of Theorem 1 (b).**  Let `n ≡ 1 (mod 4)` and
`n ≥ 5`.  If a prime `q ≡ 3 (mod 4)` divides `n + 1` and divides the squared length `S` of a column to
an odd power, then `k*(n) ≤ n − 4`.  In the classes `n ≡ 13, 17, 21 (mod 24)` of Theorem 1 (b) such a
prime exists for every `n`. -/
theorem prime_divisor_bound {n q e : ℕ} {T : ℤ} (h4 : n % 4 = 1) (hn5 : 5 ≤ n) (hq : q.Prime)
    (hq4 : q % 4 = 3) (hqn : q ∣ n + 1) (hS : colN n = (q : ℤ) ^ (2 * e + 1) * T)
    (hT : ¬ (q : ℤ) ∣ T) : ColsLe n (n - 4) := by
  apply colsLe_of_not_has
  rintro ⟨D, hD⟩
  have e1 : n - 4 + 1 = n - 3 := by omega
  rw [e1] at hD
  obtain ⟨X1, X2, Y, W, hW, hrep⟩ := OLHCancel.rep_three_cols h4 hn5 D hD
  rw [hS] at hrep
  have hqn' : (q : ℤ) ∣ (n : ℤ) + 1 := by
    have := Int.natCast_dvd_natCast.mpr hqn
    push_cast at this
    exact this
  exact OLHCancel.no_rep_prime hq hq4 hqn' hT e X1 X2 Y W hW hrep

/-- For example `k*(125) ≤ 121`, with `q = 3`: `S = 651000 = 3 · 217000`.  Theorem 1 (b) gives 122. -/
theorem prime_divisor_125 : ColsLe 125 121 := by
  have h3 := three_colN 125
  have hS : colN 125 = (3 : ℤ) ^ (2 * 0 + 1) * 217000 := by
    norm_num at h3 ⊢
    omega
  exact prime_divisor_bound (n := 125) (q := 3) (e := 0) (T := 217000) (by norm_num) (by norm_num)
    Nat.prime_three (by norm_num) (by norm_num) (by exact_mod_cast hS) (by norm_num)

/-- **Rational matrices, the reduction lemma.**  The reduction lemma holds for every family of `k` vectors
with `n` rational coordinates that are mutually orthogonal, have squared length `S` (`colN n`) and whose
coordinates sum to zero.  Nothing else is used of a design. -/
theorem rational_reduction_lemma {n k r M : ℕ} (hn : 2 ≤ n) (hM : n + r = 4 * M) (hk : k ≤ n)
    (x : ℕ → ℕ → ℚ)
    (hxx : ∀ l, l < k → ∀ l', l' < k →
      OLHCancel.dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0)
    (hx1 : ∀ l, l < k → ∑ i ∈ Finset.range n, x l i = 0) :
    ∃ a : ℕ → ℕ → ℚ, ∀ j, j < r + 1 → ∀ j', j' < r + 1 →
      OLHCancel.dot (n + r - k) (a j) (a j')
        = if j = j' then (if j = 0 then ((colN n : ℤ) : ℚ) * n else ((colN n : ℤ) : ℚ)) else 0 :=
  OLHCancel.reduction_rat hn hM hk x hxx hx1

/-- **Rational matrices, Theorem 1 (a).**  Let 4 divide `n`.  There are `n − 2` vectors with `n` rational
coordinates that are mutually orthogonal, have squared length `S` and sum to zero, that is, an
`n × (n − 2)` rational matrix with these three properties of a design, if and only if `3(n² − 1)` is a sum
of two squares. -/
theorem rational_matrices_iff {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) :
    (∃ x : ℕ → ℕ → ℚ,
      (∀ l, l < n - 2 → ∀ l', l' < n - 2 →
        OLHCancel.dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0) ∧
      (∀ l, l < n - 2 → ∑ i ∈ Finset.range n, x l i = 0)) ↔
    ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2 :=
  rat_vectors_iff hn h4

/-- For `n = 12m + 4`, the condition of Theorem 1 (a) holds exactly when `4m + 1` and `12m + 5` are both
sums of two squares. -/
theorem remark_twelve_m_plus_four (m : ℕ) :
    (∃ x y z : ℤ, z ≠ 0 ∧
        x * x + y * y = 3 * (((12 * m + 4 : ℕ) : ℤ) * ((12 * m + 4 : ℕ) : ℤ) - 1) * (z * z)) ↔
      (∃ a b : ℕ, 4 * m + 1 = a ^ 2 + b ^ 2) ∧ (∃ c d : ℕ, 12 * m + 5 = c ^ 2 + d ^ 2) :=
  law_iff_twelve m

/-! ## Section 3: where the bound is attained

The paper compares the best design known for every admissible run size from 4 to 61 with the upper
bound of Theorem 1, and `designs/README.md` has the table, also for 64, 128, 256 and 512 runs.  The
bounds below are instances of Theorem 1 and, for 64 runs, of Theorem 3 (b).  The table of
`designs/README.md` has smaller bounds at 9, 11 and 12 runs, which are not in the paper. -/

/-- The upper bounds of Theorem 1 for the run sizes of the table of `designs/README.md`: runs and bound. -/
def tableBounds : List (ℕ × ℕ) :=
  [(4, 2), (5, 2), (7, 3), (8, 5), (9, 7), (11, 9), (12, 9), (13, 9), (15, 11), (16, 14), (17, 13),
   (19, 16), (20, 17), (21, 17), (23, 19), (24, 21), (25, 24), (27, 25), (28, 26), (29, 26),
   (31, 27), (32, 29), (33, 30), (35, 32), (36, 33), (37, 33), (39, 35), (40, 38), (41, 37),
   (43, 40), (44, 41), (45, 41), (47, 43), (48, 45), (49, 48), (51, 48), (52, 50), (53, 50),
   (55, 51), (56, 53), (57, 55), (59, 57), (60, 57), (61, 57), (64, 61), (128, 125), (256, 254),
   (512, 509)]

/-- A number below `2^b` that is none of `2^0, …, 2^(b−1)` is not a power of 2. -/
theorem not_pow_two (m b : ℕ) (hb : m < 2 ^ b) (h : ∀ k < b, m ≠ 2 ^ k) : ¬ ∃ k : ℕ, m = 2 ^ k := by
  rintro ⟨k, rfl⟩
  by_cases hk : k < b
  · exact h k hk rfl
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_lt hk)
    omega

/-- **The table, "Upper bound".**  No design with `n` runs has more columns than the bound. -/
theorem table_upper_bounds : ∀ p ∈ tableBounds, ColsLe p.1 p.2 := by
  simp only [tableBounds, List.forall_mem_cons]
  exact
    ⟨theorem1_a (n := 4) (by norm_num) (by norm_num),
     fun _ _ h => odd_bound_upto_61 (i := 0) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 1) (by norm_num) h,
     theorem1_a_mod_twelve (n := 8) (by norm_num) (Or.inr (by norm_num)),
     fun _ _ h => odd_bound_upto_61 (i := 2) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 3) (by norm_num) h,
     theorem1_a_mod_twelve (n := 12) (by norm_num) (Or.inl (by norm_num)),
     fun _ _ h => odd_bound_upto_61 (i := 4) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 5) (by norm_num) h,
     theorem1_a (n := 16) (by norm_num) (by norm_num),
     fun _ _ h => odd_bound_upto_61 (i := 6) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 7) (by norm_num) h,
     theorem1_a_mod_twelve (n := 20) (by norm_num) (Or.inr (by norm_num)),
     fun _ _ h => odd_bound_upto_61 (i := 8) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 9) (by norm_num) h,
     theorem1_a_mod_twelve (n := 24) (by norm_num) (Or.inl (by norm_num)),
     fun _ _ h => odd_bound_upto_61 (i := 10) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 11) (by norm_num) h,
     theorem1_a (n := 28) (by norm_num) (by norm_num),
     fun _ _ h => odd_bound_upto_61 (i := 12) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 13) (by norm_num) h,
     theorem1_a_mod_twelve (n := 32) (by norm_num) (Or.inr (by norm_num)),
     (theorem1_b (n := 33) (by norm_num)).2.1 (Or.inr (Or.inr ⟨11, 0, 3, by decide, by norm_num,
       by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩)),
     (theorem1_b (n := 35) (by norm_num)).2.1 (Or.inr (Or.inr ⟨5, 0, 7, by decide, by norm_num,
       by norm_num, Or.inr ⟨by norm_num, Or.inl (by norm_num)⟩⟩)),
     theorem1_a_mod_twelve (n := 36) (by norm_num) (Or.inl (by norm_num)),
     fun _ _ h => odd_bound_upto_61 (i := 16) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 17) (by norm_num) h,
     theorem1_a (n := 40) (by norm_num) (by norm_num),
     fun _ _ h => odd_bound_upto_61 (i := 18) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 19) (by norm_num) h,
     theorem1_a_mod_twelve (n := 44) (by norm_num) (Or.inr (by norm_num)),
     fun _ _ h => odd_bound_upto_61 (i := 20) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 21) (by norm_num) h,
     theorem1_a_mod_twelve (n := 48) (by norm_num) (Or.inl (by norm_num)),
     fun _ _ h => odd_bound_upto_61 (i := 22) (by norm_num) h,
     (theorem1_b (n := 51) (by norm_num)).2.1 (Or.inr (Or.inr ⟨17, 0, 3, by decide, by norm_num,
       by norm_num, Or.inr ⟨by norm_num, Or.inl (by norm_num)⟩⟩)),
     theorem1_a (n := 52) (by norm_num) (by norm_num),
     fun _ _ h => odd_bound_upto_61 (i := 24) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 25) (by norm_num) h,
     theorem1_a_mod_twelve (n := 56) (by norm_num) (Or.inr (by norm_num)),
     fun _ _ h => odd_bound_upto_61 (i := 26) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 27) (by norm_num) h,
     theorem1_a_mod_twelve (n := 60) (by norm_num) (Or.inl (by norm_num)),
     fun _ _ h => odd_bound_upto_61 (i := 28) (by norm_num) h,
     colsLe_of_not_has (no_olh_pow_two 6 (by norm_num) (not_pow_two 6 3 (by norm_num) (by decide))),
     theorem1_a_mod_twelve (n := 128) (by norm_num) (Or.inr (by norm_num)),
     theorem1_a (n := 256) (by norm_num) (by norm_num),
     theorem1_a_mod_twelve (n := 512) (by norm_num) (Or.inr (by norm_num)),
     fun _ h => by cases h⟩

/-! ## Section 4.1: the border -/

/-- The border equation `u² + r² = 2(n² − 1)/3` has a solution exactly when the equation of Theorem 1
has one. -/
theorem border_iff (n : ℕ) (hn : 2 ≤ n) :
    (∃ u r : ℕ, 3 * (u * u + r * r) + 2 = 2 * (n * n)) ↔
      ∃ x y z : ℤ, z ≠ 0 ∧ x * x + y * y = 3 * ((n : ℤ) * n - 1) * (z * z) :=
  border_iff_law n hn

/-- In every solution of the border equation, `u` and `r` are odd, different and smaller than `n`: two
different levels. -/
theorem border_levels (n u r : Nat) (h4 : n % 4 = 0)
    (h : 3 * (u * u + r * r) + 2 = 2 * (n * n)) :
    u % 2 = 1 ∧ r % 2 = 1 ∧ u ≠ r ∧ u < n ∧ r < n :=
  border_shape n u r h4 h

/-! ## Section 4.1: grid designs

The designs with 16, 28 and 40 runs of Theorem 2 have `a_t + i b_t = (e + g i)(x_t + i y_t)`; that they do
is checked by the program `programs/two_circulant/grid_family.py`.  These are the general statements
behind the remark of Section 4.1. -/

/-- **Grid designs, the equations.**  If `a_t + i b_t = (e + g i)(x_t + i y_t)` for every `t`, the sum of the
autocorrelations of `a` and `b` is `e² + g²` times that of `x` and `y`. -/
theorem grid_designs_equations (q : ℕ) (e g : ℤ) (x y a b : ℕ → ℤ)
    (ha : ∀ t, a t = e * x t - g * y t) (hb : ∀ t, b t = g * x t + e * y t) (s : ℕ) :
    pcc q a a s + pcc q b b s = (e * e + g * g) * (pcc q x x s + pcc q y y s) :=
  grid_paf q e g x y a b ha hb s

/-- **Grid designs, the sequences.**  If `I² ≡ -1` and `g ≡ I e` modulo `p`, then `b_t ≡ I a_t` modulo `p`. -/
theorem grid_designs_congruence {p I e g : ℤ} (hI : p ∣ I * I + 1) (hg : p ∣ g - I * e) (x y : ℤ) :
    p ∣ (g * x + e * y) - I * (e * x - g * y) :=
  grid_congr hI hg x y

/-- **Grid designs, the columns.**  If `b_t ≡ I a_t` for every `t` and the border has `W_r ≡ I V_r`, then in
the design of Proposition 1 every entry of column `q + l` is congruent to `I` times the entry of
column `l` in the same run. -/
theorem grid_designs_columns (q f : ℕ) (a b V W : ℕ → ℤ) {p I : ℤ} (hI : p ∣ I * I + 1)
    (hab : ∀ t, p ∣ b t - I * a t) (hVW : ∀ r, p ∣ W r - I * V r) {l : ℕ} (hl : l < q) :
    ∀ z ∈ List.zip (col (tcb q f a b V W) l) (col (tcb q f a b V W) (q + l)),
      p ∣ z.2 - I * z.1 :=
  grid_columns q f a b V W hI hab hVW hl

/-- **Grid designs, the distance.**  Two runs with the entries `(x, y)` and `(x', y')` in the columns `l` and
`q + l` are at squared distance at least `4 p` in these two columns. -/
theorem grid_designs_distance {p I x x' y y' : ℤ} (hp : 0 < p) (hodd : p % 2 = 1)
    (hI : p ∣ I * I + 1) (hy : p ∣ y - I * x) (hy' : p ∣ y' - I * x') (hx2 : 2 ∣ x - x')
    (hy2 : 2 ∣ y - y') (hne : x ≠ x') :
    4 * p ≤ (x - x') * (x - x') + (y - y') * (y - y') :=
  grid_distance hp hodd hI hy hy' hx2 hy2 hne

/-! ## Section 4.1: the levels modulo `n + 1` -/

/-- Two levels of a design with an even number `n` of runs that are congruent modulo `n + 1` are equal. -/
theorem levels_modulo {n : ℕ} {x y : ℤ} (hn : n % 2 = 0) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxl : -(n : ℤ) < x) (hxu : x < n) (hyl : -(n : ℤ) < y) (hyu : y < n)
    (h : ((n : ℤ) + 1) ∣ x - y) : x = y :=
  levels_mod_inj hn hx hy hxl hxu hyl hyu h

/-! ## Section 4.2: the other powers of two -/

/-- If `m ≥ 2` is not a power of 2, then `k*(2^m) ≤ 2^m − 3`. -/
theorem powers_of_two_upper (m : ℕ) (hm : 2 ≤ m) (h : ¬ ∃ k : ℕ, m = 2 ^ k) :
    ColsLe (2 ^ m) (2 ^ m - 3) := by
  apply colsLe_of_not_has
  have h4 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have e : 2 ^ m - 3 + 1 = 2 ^ m - 2 := by omega
  rw [e]
  exact fun hD => h ((theorem3_b m hm).mp hD)

/-! ## Section 5: the designs that attain the distance bound -/

/-- **Circulant blocks with the border of two rows.**  A design of Proposition 1 whose border rows are
`(u, r)` and `(r, −u)`, that is, `V = (u, r)` and `W = (r, −u)`, attains the bound of Theorem 5.  Its runs
form two parts, the first `q` runs with the second border run and the next `q` runs with the first
border run (`borderClass q` is the part of a run).  Two runs of the same part are at squared distance
`2S`, and two runs of different parts at `2(n − 2)S/n`.  The hypotheses are conditions (i) and (ii) of
Proposition 1; condition (iii) holds for this border. -/
theorem circulant_blocks_border (q : ℕ) (a b V W : ℕ → ℤ)
    (h1 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range 2).map V).Perm (levels (q + q + 2)))
    (h1' : ((List.range q).map a ++ (List.range q).map b ++
      (List.range 2).map W).Perm (levels (q + q + 2)))
    (h2 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s = -((List.range 2).map (fun r => V r * V r)).sum)
    (hW0 : W 0 = V 1) (hW1 : W 1 = -V 0) :
    ∀ i j, i < q + q + 2 → j < q + q + 2 → i ≠ j →
      (borderClass q i = borderClass q j →
        3 * sqdist ((tcb q 2 a b V W).getD i []) ((tcb q 2 a b V W).getD j []) =
          2 * ((q + q + 2 : ℕ) : ℤ) * (((q + q + 2 : ℕ) : ℤ) ^ 2 - 1)) ∧
      (borderClass q i ≠ borderClass q j →
        3 * sqdist ((tcb q 2 a b V W).getD i []) ((tcb q 2 a b V W).getD j []) =
          2 * ((q + q : ℕ) : ℤ) * (((q + q + 2 : ℕ) : ℤ) ^ 2 - 1)) :=
  border_two_distances q a b V W h1 h1' h2 hW0 hW1

/-- The designs of Theorem 3 (a), among them the design with 256 runs: there is a design with `n = 2^(2^k)`
runs and `n − 2` columns in which every two runs are at squared distance `2S` or `2S(n − 2)/n`, no two
runs are closer than the bound of Theorem 5, and both distances occur. -/
theorem distances_theorem3_a (k : ℕ) (hk : 2 ≤ k) :
    ∃ rows : List (List ℤ), IsOLH (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) rows ∧
      (∀ i j, i < 2 ^ (2 ^ k) → j < 2 ^ (2 ^ k) → i ≠ j →
        3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k) : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1) ∨
          3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (∀ i j, i < 2 ^ (2 ^ k) → j < 2 ^ (2 ^ k) → i ≠ j →
        2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1) ≤
          3 * sqdist (rows.getD i []) (rows.getD j [])) ∧
      (∃ i j, i < 2 ^ (2 ^ k) ∧ j < 2 ^ (2 ^ k) ∧ i ≠ j ∧
        3 * sqdist (rows.getD i []) (rows.getD j []) =
          2 * ((2 ^ (2 ^ k) - 2 : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (∃ i j, i < 2 ^ (2 ^ k) ∧ j < 2 ^ (2 ^ k) ∧ i ≠ j ∧
        3 * sqdist (rows.getD i []) (rows.getD j []) =
          2 * ((2 ^ (2 ^ k) : ℕ) : ℤ) * ((((2 ^ (2 ^ k) : ℕ) : ℤ)) ^ 2 - 1)) :=
  rule_attains_all k hk

end OLH
