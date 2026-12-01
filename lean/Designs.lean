import Designs.Run64
import Designs.Small
import Theorem2
import Theorem3

/-!
# Table 2 and the designs of Appendix A

* `table2_designs`: for every row of Table 2 with an entry in the column "Our designs", an orthogonal
  Latin hypercube with these numbers of runs and columns exists.
* `table2_upper_bounds`: the column "Upper bound".
* `table2_known_values`: the column "k*(n) where known", apart from 8 and 9 runs, which are taken from
  the literature.
* `small_run_sizes`: the first open question of Section 6.
* `further_two_circulant`, `further_four_circulant`, `three_more_40`: the further designs that
  Section 4.1 and Appendix A mention.

The designs from circulant blocks are checked through Propositions 1 and 2 (`Theorem2/Examples*.lean`),
the designs for 32, 128, 256 and 512 runs are those of Theorem 3, the design with 64 runs and 60 columns
is checked column by column (`Designs/Run64.lean`), and the designs with 11, 12 and 13 runs are in
`Designs/Small.lean`.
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

/-- Table 2, the column "Our designs": runs and columns. -/
def table2Designs : List (ℕ × ℕ) :=
  [(11, 8), (15, 10), (16, 14), (17, 12), (19, 14), (20, 12), (21, 12), (23, 18), (24, 18),
   (25, 18), (27, 22), (28, 26), (29, 26), (31, 24), (32, 28), (33, 28), (35, 28), (36, 28),
   (37, 28), (39, 32), (40, 38), (41, 36), (43, 36), (44, 36), (45, 36), (47, 40), (48, 40),
   (49, 40), (51, 44), (52, 48), (53, 44), (55, 48), (56, 52), (57, 52), (59, 48), (60, 52),
   (61, 52), (64, 60), (128, 112), (256, 254), (512, 508)]

/-- **Table 2, "Our designs".**  Each of these designs exists. -/
theorem table2_designs : ∀ p ∈ table2Designs, HasOLH p.1 p.2 := by
  simp only [table2Designs, List.forall_mem_cons]
  exact
    ⟨exists_olh_11_8,
     ⟨m15, m15_two_circulant⟩,
     ⟨m16, m16_two_circulant⟩,
     ⟨fc17, olh_17_12_four_circulant⟩,
     ⟨m19, m19_two_circulant⟩,
     ⟨fc20, olh_20_12_four_circulant⟩,
     ⟨fc21, olh_21_12_four_circulant⟩,
     ⟨m23, m23_two_circulant⟩,
     ⟨m24, m24_two_circulant⟩,
     ⟨m25, m25_two_circulant⟩,
     ⟨m27, m27_two_circulant⟩,
     ⟨m28, m28_two_circulant⟩,
     ⟨m29, m29_two_circulant⟩,
     ⟨fc31, olh_31_24_four_circulant⟩,
     theorem3_b 2 1 (by norm_num),
     ⟨fc33, olh_33_28_four_circulant⟩,
     ⟨fc35, olh_35_28_four_circulant⟩,
     ⟨fc36, olh_36_28_four_circulant⟩,
     ⟨fc37, olh_37_28_four_circulant⟩,
     ⟨fc39, olh_39_32_four_circulant⟩,
     ⟨m40, m40_two_circulant⟩,
     ⟨fc41, olh_41_36_four_circulant⟩,
     ⟨fc43, olh_43_36_four_circulant⟩,
     ⟨fc44, olh_44_36_four_circulant⟩,
     ⟨fc45, olh_45_36_four_circulant⟩,
     ⟨fc47, olh_47_40_four_circulant⟩,
     ⟨fc48, olh_48_40_four_circulant⟩,
     ⟨fc49, olh_49_40_four_circulant⟩,
     ⟨fc51, olh_51_44_four_circulant⟩,
     ⟨fc52, olh_52_48_four_circulant⟩,
     ⟨fc53, olh_53_44_four_circulant⟩,
     ⟨fc55, olh_55_48_four_circulant⟩,
     ⟨fc56, olh_56_52_four_circulant⟩,
     ⟨fc57, olh_57_52_four_circulant⟩,
     ⟨fc59, olh_59_48_four_circulant⟩,
     ⟨fc60, olh_60_52_four_circulant⟩,
     ⟨fc61, olh_61_52_four_circulant⟩,
     ⟨rule64, olh_64_60⟩,
     theorem3_b 2 3 (by norm_num),
     (theorem3_a 3 (by norm_num)).1,
     theorem3_b 3 1 (by norm_num),
     fun _ h => by cases h⟩

/-- Table 2, the column "Upper bound": runs and bound. -/
def table2Bounds : List (ℕ × ℕ) :=
  [(4, 2), (5, 2), (7, 3), (8, 5), (9, 7), (11, 9), (12, 9), (13, 9), (15, 11), (16, 14), (17, 13),
   (19, 16), (20, 17), (21, 17), (23, 19), (24, 21), (25, 24), (27, 25), (28, 26), (29, 26),
   (31, 27), (32, 29), (33, 30), (35, 32), (36, 33), (37, 33), (39, 35), (40, 38), (41, 37),
   (43, 40), (44, 41), (45, 41), (47, 43), (48, 45), (49, 48), (51, 48), (52, 50), (53, 50),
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

/-- **Section 6, small run sizes.**  `k*(11)`, `k*(12)` and `k*(13)` are each 8 or 9, `k*(15)` is 10
or 11, `k*(17)` is 12 or 13 and `k*(23)` is 18 or 19. -/
theorem small_run_sizes :
    (HasOLH 11 8 ∧ ColsLe 11 9) ∧ (HasOLH 12 8 ∧ ColsLe 12 9) ∧ (HasOLH 13 8 ∧ ColsLe 13 9) ∧
      (HasOLH 15 10 ∧ ColsLe 15 11) ∧ (HasOLH 17 12 ∧ ColsLe 17 13) ∧ (HasOLH 23 18 ∧ ColsLe 23 19) :=
  ⟨kstar_11_bounds, kstar_12_bounds,
   ⟨exists_olh_13_8, fun _ _ h => odd_bound_upto_61 (i := 4) (by norm_num) h⟩,
   ⟨⟨m15, m15_two_circulant⟩, fun _ _ h => odd_bound_upto_61 (i := 5) (by norm_num) h⟩,
   ⟨⟨fc17, olh_17_12_four_circulant⟩, fun _ _ h => odd_bound_upto_61 (i := 6) (by norm_num) h⟩,
   ⟨⟨m23, m23_two_circulant⟩, fun _ _ h => odd_bound_upto_61 (i := 9) (by norm_num) h⟩⟩

/-- **Section 4.1.**  The eight further designs from Proposition 1, with 15 to 27 runs. -/
theorem further_two_circulant :
    HasOLH 15 10 ∧ HasOLH 17 10 ∧ HasOLH 19 14 ∧ HasOLH 20 10 ∧ HasOLH 23 18 ∧ HasOLH 24 18 ∧
      HasOLH 25 18 ∧ HasOLH 27 22 :=
  ⟨⟨m15, m15_two_circulant⟩, ⟨m17, m17_two_circulant⟩, ⟨m19, m19_two_circulant⟩, ⟨m20, m20_two_circulant⟩, ⟨m23, m23_two_circulant⟩,
   ⟨m24, m24_two_circulant⟩, ⟨m25, m25_two_circulant⟩, ⟨m27, m27_two_circulant⟩⟩

/-- **Section 4.1.**  The designs from Proposition 2 with `n − 4` columns for 32 and 40 runs (the other
twenty-three further designs from Proposition 2 are rows of Table 2). -/
theorem further_four_circulant : HasOLH 32 28 ∧ HasOLH 40 36 :=
  ⟨⟨fc32, olh_32_28_four_circulant⟩, ⟨fc40, olh_40_36_four_circulant⟩⟩

/-- **Appendix A.**  Three more designs with 40 runs and 38 columns from Proposition 1; the four
designs are different. -/
theorem three_more_40 :
    IsOLH 40 38 m40b ∧ IsOLH 40 38 m40c ∧ IsOLH 40 38 m40d ∧ [m40, m40b, m40c, m40d].Nodup :=
  ⟨m40b_two_circulant, m40c_two_circulant, m40d_two_circulant, by decide +kernel⟩

end OLH
