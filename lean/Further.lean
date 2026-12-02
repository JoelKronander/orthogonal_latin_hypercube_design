import Theorem2
import Theorem3
import Theorem5
import Theorem6
import Theorem6.ModP
import Remarks
import Further.Couple

/-!
# Further statements, which the paper does not use

General statements that earlier versions of the paper had.  They are stated here with the same care as
the statements of the paper.  Like the other files, this one has no designs: the designs of the
repository are checked by `../designs/check_designs.py`.

* Four circulant blocks in the Goethals–Seidel array with a border (`four_blocks`), and the distances
  inside a block (`four_blocks_distance`).  Most designs of `../designs` for 17 to 61 runs have this
  form.
* The upper bounds of the table of `../designs/README.md` (`table_upper_bounds`).
* Corollary 1 for 52 runs and 48 columns (`corollary1_52_48`), and the runs of a design of Theorem 6
  modulo a prime (`runs_modulo_p`).
* The coupling for squares of prime powers (`squares`).
* The general form behind the classes modulo 24 of Theorem 1 (b): a prime `q ≡ 3 (mod 4)` that divides
  `n + 1` and divides `S` to an odd power (`prime_divisor_bound`, `prime_divisor_125`).
-/

namespace OLH

open OLHForms OLHTour OLHCouple OLHDist OLHCirc Finset

/-! ## Four circulant blocks -/

/-- **Four circulant blocks with a border.**  `gs q f z a b c d k0 k1 k2 k3` is the Goethals–Seidel array of the four circulant
blocks with the `f` border rows `(k0, k1, k2, k3)` and `z` rows of zeros.  The hypotheses are
conditions (i), (ii) and (iii), with `rho` the squared length of a border column. -/
theorem four_blocks (q f z : ℕ) (a b c d k0 k1 k2 k3 : ℕ → ℤ) (rho : ℤ)
    (hp0 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range q).map (fun t => -c t) ++ (List.range q).map (fun t => -d t) ++
      (List.range f).map k0 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hp1 : ((List.range q).map a ++ (List.range q).map b ++
      (List.range q).map c ++ (List.range q).map (fun t => -d t) ++
      (List.range f).map k1 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hp2 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range q).map c ++ (List.range q).map d ++
      (List.range f).map k2 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hp3 : ((List.range q).map a ++ (List.range q).map b ++
      (List.range q).map (fun t => -c t) ++ (List.range q).map d ++
      (List.range f).map k3 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hk01 : ((List.range f).map (fun r => k0 r * k1 r)).sum = 0)
    (hk02 : ((List.range f).map (fun r => k0 r * k2 r)).sum = 0)
    (hk03 : ((List.range f).map (fun r => k0 r * k3 r)).sum = 0)
    (hk12 : ((List.range f).map (fun r => k1 r * k2 r)).sum = 0)
    (hk13 : ((List.range f).map (fun r => k1 r * k3 r)).sum = 0)
    (hk23 : ((List.range f).map (fun r => k2 r * k3 r)).sum = 0)
    (hk00 : ((List.range f).map (fun r => k0 r * k0 r)).sum = rho)
    (hk11 : ((List.range f).map (fun r => k1 r * k1 r)).sum = rho)
    (hk22 : ((List.range f).map (fun r => k2 r * k2 r)).sum = rho)
    (hk33 : ((List.range f).map (fun r => k3 r * k3 r)).sum = rho)
    (h3 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s + pcc q c c s + pcc q d d s = -rho) :
    IsOLH (q + q + q + q + f + z) (q + q + q + q) (gs q f z a b c d k0 k1 k2 k3) :=
  four_circulant q f z a b c d k0 k1 k2 k3 rho hp0 hp1 hp2 hp3 hk01 hk02 hk03 hk12 hk13 hk23 hk00 hk11 hk22 hk33 h3

/-- **Four circulant blocks, the distances.**  Under conditions (i) and (iii) of `four_blocks`, with `ρ` the
squared length of a column of `K`, two different runs of the same block of the Goethals–Seidel array
are at squared distance `2S`. -/
theorem four_blocks_distance (q f z : ℕ) (a b c d k0 : ℕ → ℤ) (rho : ℤ)
    (hp0 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range q).map (fun t => -c t) ++ (List.range q).map (fun t => -d t) ++
      (List.range f).map k0 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hk00 : ((List.range f).map (fun r => k0 r * k0 r)).sum = rho)
    (h3 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s + pcc q c c s + pcc q d d s = -rho)
    {i i' : ℕ} (hi : i < q) (hi' : i' < q) (hne : i ≠ i') :
    3 * sqdist (gRow0 q a b c d i) (gRow0 q a b c d i') =
        2 * ((q + q + q + q + f + z : ℕ) : ℤ) * (((q + q + q + q + f + z : ℕ) : ℤ) ^ 2 - 1) ∧
      3 * sqdist (gRow1 q a b c d i) (gRow1 q a b c d i') =
        2 * ((q + q + q + q + f + z : ℕ) : ℤ) * (((q + q + q + q + f + z : ℕ) : ℤ) ^ 2 - 1) ∧
      3 * sqdist (gRow2 q a b c d i) (gRow2 q a b c d i') =
        2 * ((q + q + q + q + f + z : ℕ) : ℤ) * (((q + q + q + q + f + z : ℕ) : ℤ) ^ 2 - 1) ∧
      3 * sqdist (gRow3 q a b c d i) (gRow3 q a b c d i') =
        2 * ((q + q + q + q + f + z : ℕ) : ℤ) * (((q + q + q + q + f + z : ℕ) : ℤ) ^ 2 - 1) :=
  block_distance4 q f z a b c d k0 rho hp0 hk00 h3 hi hi' hne

/-! ## The table of `designs/README.md` -/

/-- The table of `designs/README.md`, the column "Upper bound": runs and bound. -/
def tableBounds : List (ℕ × ℕ) :=
  [(4, 2), (5, 2), (7, 3), (8, 5), (9, 7), (11, 9), (12, 9), (13, 9), (15, 11), (16, 14), (17, 13),
   (19, 16), (20, 17), (21, 17), (23, 19), (24, 21), (25, 24), (27, 25), (28, 26), (29, 26),
   (31, 27), (32, 29), (33, 31), (35, 33), (36, 33), (37, 33), (39, 35), (40, 38), (41, 37),
   (43, 40), (44, 41), (45, 41), (47, 43), (48, 45), (49, 48), (51, 49), (52, 50), (53, 50),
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
     fun _ _ h => odd_bound_upto_61 (i := 14) (by norm_num) h,
     fun _ _ h => odd_bound_upto_61 (i := 15) (by norm_num) h,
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
     fun _ _ h => odd_bound_upto_61 (i := 23) (by norm_num) h,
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

/-! ## Theorem 1 (b): the general form behind the classes modulo 24 -/

/-- Let `n ≡ 1 (mod 4)` and `n ≥ 5`.  If a prime `q ≡ 3 (mod 4)` divides `n + 1` and divides the squared
length `S` of a column to an odd power, then `k*(n) ≤ n − 4`.  In the classes `n ≡ 13, 17, 21 (mod 24)`
of Theorem 1 (b) such a prime exists for every `n`. -/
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
  exact OLHCancel.no_rep_prime hq hq4 hqn' hT e W.natAbs X1 X2 Y W rfl hW hrep

/-- For example `k*(125) ≤ 121`, with `q = 3`: `S = 651000 = 3 · 217000`.  Theorem 1 (b) gives 122. -/
theorem prime_divisor_125 : ColsLe 125 121 := by
  have h3 := three_colN 125
  have hS : colN 125 = (3 : ℤ) ^ (2 * 0 + 1) * 217000 := by
    norm_num at h3 ⊢
    omega
  exact prime_divisor_bound (n := 125) (q := 3) (e := 0) (T := 217000) (by norm_num) (by norm_num)
    Nat.prime_three (by norm_num) (by norm_num) (by exact_mod_cast hS) (by norm_num)

/-! ## Distances -/

/-- Corollary 1 for 52 runs and 48 columns.   Every OLH(52, 48) has two runs closer than the bound. -/
theorem corollary1_52_48 {rows : List (List ℤ)} (h : IsOLH 52 48 rows) :
    ∃ i j, i < 52 ∧ j < 52 ∧ i ≠ j ∧
      3 * sqdist (rows.getD i []) (rows.getD j []) < 2 * (48 : ℕ) * (((52 : ℕ) : ℤ) ^ 2 - 1) :=
  below_bound_52_48 h

/-- **The runs modulo a prime.**  In the situation of Theorem 6 let `p` be a
prime that divides `(n² − 1)/3`.  For integer coefficients `z`, the combination `Σ z_l · (column l)`
vanishes modulo `p` exactly when `z` is, modulo `p`, an integer combination of the runs.  So modulo `p`
the runs generate a code of length `n − 2` that is equal to its dual. -/
theorem runs_modulo_p {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : IsOLH n (n - 2) rows)
    {p : ℕ} (hp : p.Prime) (hpA : p ∣ (n * n - 1) / 3) (z : ℕ → ℤ) :
    (∀ i, i < n → (p : ℤ) ∣ ∑ l ∈ range (n - 2), ent rows i l * z l) ↔
      ∃ y : ℕ → ℤ, ∀ l, l < n - 2 → (p : ℤ) ∣ z l - ∑ i ∈ range n, y i * ent rows i l :=
  self_dual_mod_p hn h2 h3 hsf h hp hpA z

/-! ## Squares -/

/-- The coupling of Lin, Mukerjee and Tang (2009): for a prime power `q`, an OLH(q, p) gives an orthogonal
Latin hypercube with `q²` runs and `2⌊(q + 1)/2⌋ p` columns. -/
theorem squares {q p : ℕ} (hq : IsPrimePow q)
    (h : ∃ L : List (List ℤ), IsOLH q p L) :
    ∃ D : List (List ℤ), IsOLH (q * q) (p * (2 * ((q + 1) / 2))) D :=
  exists_couple_primePow hq h

end OLH
