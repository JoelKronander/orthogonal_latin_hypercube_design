import Table2.Small
import Theorem2
import Theorem3

/-!
# Table 2: the upper bounds and the known values

* `table2_upper_bounds`: the column "Upper bound".
* `table2_known_values`: the column "k*(n) where known", apart from 8 and 9 runs, which are taken from
  the literature.
* `small_run_sizes`: the first open question of Section 6, for 11, 12 and 13 runs.

The column "Our designs" is not a statement of Lean.  The designs of Theorem 2 and of Theorem 3 are
proved there, and the designs with 11, 12 and 13 runs are in `Table2/Small.lean`; every design of the
column is a file in `../designs`, and the program `check_designs.py` there checks it against the
definition with exact integer arithmetic.
-/

namespace OLH

open OLHCirc OLHForms

/-- A number below `2^b` that is none of `2^0, …, 2^(b−1)` is not a power of 2. -/
theorem not_pow_two (m b : ℕ) (hb : m < 2 ^ b) (h : ∀ k < b, m ≠ 2 ^ k) : ¬ ∃ k : ℕ, m = 2 ^ k := by
  rintro ⟨k, rfl⟩
  by_cases hk : k < b
  · exact h k hk rfl
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_lt hk)
    omega

/-- Table 2, the column "Upper bound": runs and bound. -/
def table2Bounds : List (ℕ × ℕ) :=
  [(4, 2), (5, 2), (7, 3), (8, 5), (9, 7), (11, 9), (12, 9), (13, 9), (15, 11), (16, 14), (17, 13),
   (19, 16), (20, 17), (21, 17), (23, 19), (24, 21), (25, 24), (27, 25), (28, 26), (29, 26),
   (31, 27), (32, 29), (33, 31), (35, 33), (36, 33), (37, 33), (39, 35), (40, 38), (41, 37),
   (43, 40), (44, 41), (45, 41), (47, 43), (48, 45), (49, 48), (51, 49), (52, 50), (53, 50),
   (55, 51), (56, 53), (57, 55), (59, 57), (60, 57), (61, 57), (64, 61), (128, 125), (256, 254),
   (512, 509)]

/-- **Table 2, "Upper bound".**  No design with `n` runs has more columns than the bound. -/
theorem table2_upper_bounds : ∀ p ∈ table2Bounds, ColsLe p.1 p.2 := by
  simp only [table2Bounds, List.forall_mem_cons]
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

/-- **Table 2, "k*(n) where known".**  (The values for 8 and 9 runs are from the literature.) -/
theorem table2_known_values :
    KStar 4 2 ∧ KStar 5 2 ∧ KStar 7 3 ∧ KStar 16 14 ∧ KStar 28 26 ∧ KStar 29 26 ∧ KStar 40 38 ∧ KStar 52 50 ∧
      KStar 256 254 :=
  ⟨⟨⟨_, olh_4_2⟩, theorem1_a (n := 4) (by norm_num) (by norm_num)⟩, kstar_5, kstar_7,
   theorem2_a.1, theorem2_a.2.1, theorem2_a.2.2.1, theorem2_a.2.2.2.1, theorem2_a.2.2.2.2, theorem3_a 3 (by norm_num)⟩

/-- **Section 6, small run sizes.**  `k*(11)`, `k*(12)` and `k*(13)` are each 8 or 9.  (For 15, 17 and
23 runs the upper bounds 11, 13 and 19 are in `table2_upper_bounds`, and the designs with 10, 12 and 18
columns are files in `../designs`.) -/
theorem small_run_sizes :
    (HasOLH 11 8 ∧ ColsLe 11 9) ∧ (HasOLH 12 8 ∧ ColsLe 12 9) ∧ (HasOLH 13 8 ∧ ColsLe 13 9) :=
  ⟨kstar_11_bounds, kstar_12_bounds,
   ⟨exists_olh_13_8, fun _ _ h => odd_bound_upto_61 (i := 4) (by norm_num) h⟩⟩

end OLH
