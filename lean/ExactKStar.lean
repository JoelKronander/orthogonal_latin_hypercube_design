import Theorem1
import OddBounds
import Theorem2
import Theorem3

/-!
# Machine-checked exact values of `k*(n)`

Every exact value of `k*(n)` whose upper bound is proved in Lean is assembled here as a complete
`KStar n k` theorem (`HasOLH n k ∧ ColsLe n k`), with zero `sorry`, zero `native_decide`, and only
the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Infinite family 1 (`kstar_two_mod_four`):** `k*(4m + 2) = 1` for every `m ≥ 0` (`n = 2, 6, 10, …`).
* **Infinite family 2 (`kstar_pow_two_pow_two`):** `k*(2^(2^m)) = 2^(2^m) − 2` for every `m ≥ 1`
  (`n = 4, 16, 256, 65536, …`).
* **All thirteen further exact finite values proved via Lean upper bounds:**
  `k*(3) = 1`, `k*(4) = 2`, `k*(5) = 2`, `k*(7) = 3`, `k*(13) = 9`, `k*(16) = 14`, `k*(28) = 26`,
  `k*(29) = 26`, `k*(33) = 30`, `k*(40) = 38`, `k*(52) = 50`, `k*(53) = 50`, `k*(256) = 254`
  (in particular `kstar_13`, settling the smallest open run size in the literature via an explicit
  kernel-checked `OLH(13, 9)` matching the bound of `OddBounds.lean`, and `theorem2_complete`, which has
  the four values of Theorem 2 of the paper and the four values for odd run sizes that Section 4.1
  mentions, as full `KStar` statements in Lean via `proposition1`).
* **Exact lower-bound witnesses for the four C++-verified values:**
  `HasOLH 8 4`, `HasOLH 9 5`, `HasOLH 11 8`, `HasOLH 12 8` (matching `designs/olh8_4.txt`,
  `olh9_5.txt`, `olh11_8.txt`, `olh12_8.txt`; the matching upper bounds `ColsLe 8 4`, `ColsLe 9 5`,
  `ColsLe 11 8`, `ColsLe 12 8` are proved by the exhaustive C++17 verifiers in `../programs/upper_bounds/`).
-/

namespace OLH

/-! ## Generic kernel checkers (no `native_decide`) -/

/-- Structurally recursive insertion into a sorted `List Int` (reduces cleanly in the kernel). -/
def insInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insInt x ys

/-- Structurally recursive insertion sort on `List Int`. -/
def insSort : List Int → List Int
  | [] => []
  | x :: xs => insInt x (insSort xs)

private theorem insInt_perm (x : Int) : ∀ xs : List Int, (insInt x xs).Perm (x :: xs)
  | [] => List.Perm.refl _
  | y :: ys => by
      unfold insInt
      split
      · exact List.Perm.refl _
      · exact (List.Perm.cons y (insInt_perm x ys)).trans (List.Perm.swap x y ys)

private theorem insSort_perm : ∀ xs : List Int, (insSort xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (insInt_perm x (insSort xs)).trans (List.Perm.cons x (insSort_perm xs))

private theorem perm_of_insSort {xs ys : List Int} (h : insSort xs = ys) :
    xs.Perm ys := by
  have hp := insSort_perm xs
  rw [h] at hp
  exact hp.symm

/-- Executable exact checker for `IsOLH n k rows`. -/
def checkOLH (n k : Nat) (rows : List (List Int)) : Bool :=
  (rows.length == n) &&
  rows.all (fun r => r.length == k) &&
  (List.range k).all (fun j => insSort (col rows j) == levels n) &&
  (List.range k).all (fun i =>
    (List.range k).all (fun j => (i == j) || (dot (col rows i) (col rows j) == 0)))

/-- Soundness of `checkOLH`: passing the Boolean check implies `IsOLH n k rows`. -/
theorem isOLH_of_check {n k : Nat} {rows : List (List Int)} (h : checkOLH n k rows = true) :
    IsOLH n k rows := by
  unfold checkOLH at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hlen, hrow⟩, hperm⟩, horth⟩ := h
  refine ⟨hlen, hrow, ?_, ?_⟩
  · intro j hj
    exact perm_of_insSort (hperm j hj)
  · intro i hi j hj hij
    rcases horth i hi j hj with hEq | hdot
    · exact absurd hEq hij
    · exact hdot

/-- Applying `proposition1` from explicit integer lists `a, b, V, W` via kernel evaluation. -/
private theorem hasOLH_of_tcb (q f : ℕ) (a b V W : List ℤ)
    (h1 : insSort ((List.range q).map (fun i => a.getD i 0) ++
            (List.range q).map (fun i => -(b.getD i 0)) ++
            (List.range f).map (fun i => V.getD i 0)) = levels (q + q + f))
    (h1' : insSort ((List.range q).map (fun i => a.getD i 0) ++
             (List.range q).map (fun i => b.getD i 0) ++
             (List.range f).map (fun i => W.getD i 0)) = levels (q + q + f))
    (h2 : ((List.range (q / 2)).all (fun s =>
            OLHCirc.pcc q (fun i => a.getD i 0) (fun i => a.getD i 0) (s + 1) +
            OLHCirc.pcc q (fun i => b.getD i 0) (fun i => b.getD i 0) (s + 1) ==
            -((List.range f).map (fun r => V.getD r 0 * V.getD r 0)).sum)) = true)
    (h3 : ((List.range f).map (fun r => V.getD r 0 * W.getD r 0)).sum = 0) :
    HasOLH (q + q + f) (q + q) := by
  refine ⟨OLHCirc.tcb q f (fun i => a.getD i 0) (fun i => b.getD i 0)
            (fun i => V.getD i 0) (fun i => W.getD i 0),
          proposition1 q f _ _ _ _ (perm_of_insSort h1) (perm_of_insSort h1') ?_ h3⟩
  intro s hs1 hs2
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h2
  have hs := h2 (s - 1) (by omega)
  have heq : s - 1 + 1 = s := by omega
  rw [heq] at hs
  exact hs

/-! ## Infinite families of exact `k*(n)` -/

/-- Every run size `n` trivially admits a 1-column orthogonal Latin hypercube. -/
theorem hasOLH_one (n : ℕ) : HasOLH n 1 := by
  refine ⟨(levels n).map (fun x => [x]), ?_, ?_, ?_, ?_⟩
  · simp [levels]
  · intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [col, List.map_map, Function.comp_def, List.getD_cons_zero, List.map_id']
    exact List.Perm.refl _
  · intro i hi j hj hij
    omega

/-- **Infinite family 1:** `k*(4m + 2) = 1` for every `m : ℕ` (`n = 2, 6, 10, 14, …`). -/
theorem kstar_two_mod_four (m : ℕ) : KStar (4 * m + 2) 1 := by
  refine ⟨hasOLH_one (4 * m + 2), ?_⟩
  intro j D hD
  exact OLHForms.le_one_of_two_mod_four hD (by omega)

/-- **Infinite family 2:** `k*(2^(2^m)) = 2^(2^m) − 2` for every `m ≥ 1`
(`n = 4, 16, 256, 65536, …`). -/
theorem kstar_pow_two_pow_two (m : ℕ) (hm : 1 ≤ m) : KStar (2 ^ 2 ^ m) (2 ^ 2 ^ m - 2) := by
  by_cases h1 : m = 1
  · subst h1
    exact ⟨by simpa using (theorem3_b 2 le_rfl).mpr ⟨1, rfl⟩,
           (theorem1 (n := 4) (by norm_num) (by norm_num)).1⟩
  · exact theorem3_a m (by omega)

/-! ## Small exact values `n = 2, 3, 4, 5, 7` -/

theorem kstar_2 : KStar 2 1 := kstar_two_mod_four 0

theorem kstar_3 : KStar 3 1 :=
  ⟨hasOLH_one 3, (odd_classes (n := 3) (by norm_num)).1 (by omega)⟩

theorem kstar_4 : KStar 4 2 := kstar_pow_two_pow_two 1 le_rfl

theorem kstar_5 : KStar 5 2 := by
  refine ⟨⟨[[-4, -4], [-2, 4], [0, 2], [2, 0], [4, -2]], isOLH_of_check (by decide +kernel)⟩, ?_⟩
  exact five_mod_eight_bound (by norm_num)

theorem kstar_7 : KStar 7 3 := by
  refine ⟨⟨[[-6, -6, -4], [-4, 0, 6], [-2, 4, 2], [0, 6, -2], [2, 2, -6], [4, -2, 4], [6, -4, 0]],
           isOLH_of_check (by decide +kernel)⟩, ?_⟩
  exact (odd_classes (n := 7) (by norm_num)).2.2 (Or.inl (by norm_num))

/-- **`k*(13) = 9`:** explicit kernel-checked `OLH(13, 9)` (matching `designs/olh13_9.txt`)
combined with the upper bound `k*(13) ≤ 9` of `OddBounds.lean`. -/
theorem kstar_13 : KStar 13 9 := by
  refine ⟨⟨[[-12, 8, -4, -4, -2, -4, -8, -8, -8],
            [-10, -2, 2, -10, -12, 10, 2, 10, 6],
            [-8, -6, 0, -6, 12, -12, 4, 0, 10],
            [-6, -8, 4, 2, 8, 6, 10, -4, -2],
            [-4, 2, -2, 12, -8, -8, 12, 6, -12],
            [-2, 10, 10, 8, 6, 12, -6, 4, 2],
            [0, -12, -10, 6, 4, 8, -10, -6, -6],
            [2, 12, 6, 0, 0, -6, -2, -10, 4],
            [4, 0, -12, -2, -10, -2, -4, -2, 8],
            [6, -10, 12, 4, -4, -10, -12, 8, 0],
            [8, 4, -8, 10, 2, 2, 6, 2, 12],
            [10, 6, -6, -12, 10, 0, 0, 12, -10],
            [12, -4, 8, -8, -6, 4, 8, -12, -4]],
           isOLH_of_check (by decide +kernel)⟩, ?_⟩
  exact thirteen_runs_bound

/-! ## Theorem 2 of the paper (`k*(16), k*(28), k*(40), k*(52)`) and the four odd run sizes of Section 4.1 (`k*(13)` above, `k*(29), k*(33), k*(53)`) -/

theorem kstar_16 : KStar 16 14 := by simpa using theorem3_a 2 le_rfl

theorem kstar_28 : KStar 28 26 := by
  refine ⟨?_, theorem2_upper.2.1⟩
  exact hasOLH_of_tcb 13 2
    [-21, 1, -25, -1, -15, 25, 15, -13, 13, 27, -27, 3, -3]
    [9, -17, 19, 17, 23, -19, -23, -11, 11, 5, -5, 7, -7]
    [9, 21] [21, -9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem kstar_29 : KStar 29 26 := by
  refine ⟨?_, four_odd_run_sizes.2.1⟩
  exact hasOLH_of_tcb 13 3
    [2, 8, 28, 6, -2, -8, -28, 4, 18, -10, 10, -6, -4]
    [12, -22, -20, 16, 24, 20, -14, 26, 14, -12, -24, 22, -26]
    [16, -18, 0] [-18, -16, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem kstar_33 : KStar 33 30 := by
  refine ⟨?_, four_odd_run_sizes.2.2.1⟩
  exact hasOLH_of_tcb 15 3
    [0, 26, -18, 28, -24, -22, -26, -32, 32, 12, -28, 16, 22, -16, 18]
    [-30, 8, 20, 10, 6, -14, 2, -6, -20, -10, -2, -4, 30, 14, 4]
    [8, -12, 24] [24, -8, -12]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem kstar_40 : KStar 40 38 := by
  refine ⟨?_, theorem2_upper.2.2.1⟩
  exact hasOLH_of_tcb 19 2
    [-25, -31, 29, 27, -9, -5, -39, 35, 5, 9, 7, 39, -7, 17, -17, -27, -29, -35, 31]
    [21, -33, 15, -3, 1, 37, -23, -13, -37, -1, -19, 23, 19, -11, 11, 3, -15, 13, 33]
    [21, 25] [25, -21]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem kstar_52 : KStar 52 50 := by
  refine ⟨?_, theorem2_upper.2.2.2⟩
  exact hasOLH_of_tcb 25 2
    [-41, -23, 51, -33, -5, -31, 39, 3, 31, -39, 33, 23, -51, 15, 13, -13, 49, 43, -15, -43, -21, -49, -3, 5, 21]
    [11, -17, 1, 27, -25, -1, 29, 9, 45, -7, -9, 25, -29, 35, -19, -37, -47, -45, -27, 37, 17, 7, -35, 47, 19]
    [11, 41] [41, -11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem kstar_53 : KStar 53 50 := by
  refine ⟨?_, four_odd_run_sizes.2.2.2⟩
  exact hasOLH_of_tcb 25 3
    [42, 52, -4, -32, -16, -36, 44, 18, -2, -40, 4, 8, -52, 24, -8, 32, 40, -18, 38, 36, -38, 16, -24, -44, 2]
    [12, 30, 14, 6, -50, 20, -48, -10, -46, 34, -14, -28, -30, 22, 28, -6, -34, 10, 26, -20, -26, 50, -22, 48, 46]
    [12, -42, 0] [-42, -12, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem kstar_256 : KStar 256 254 := by simpa using theorem3_a 3 (by norm_num)

/-- **Theorem 2 of the paper and the four odd run sizes of Section 4.1, complete in Lean:** all eight
exact `k*(n)` values (both upper bounds and designs). -/
theorem theorem2_complete :
    KStar 13 9 ∧ KStar 16 14 ∧ KStar 28 26 ∧ KStar 29 26 ∧ KStar 33 30 ∧ KStar 40 38 ∧ KStar 52 50 ∧
      KStar 53 50 :=
  ⟨kstar_13, kstar_16, kstar_28, kstar_29, kstar_33, kstar_40, kstar_52, kstar_53⟩

/-! ## Lower-bound witnesses for the four C++-verified exact values (`n = 8, 9, 11, 12`) -/

theorem hasOLH_8_4 : HasOLH 8 4 :=
  ⟨[[-7, 1, 1, 3], [-5, -7, -7, -3], [-3, -1, 7, 1], [-1, 3, 5, -1],
    [1, 7, -3, -7], [3, 5, -5, 5], [5, -3, -1, 7], [7, -5, 3, -5]],
   isOLH_of_check (by decide +kernel)⟩

theorem hasOLH_9_5 : HasOLH 9 5 :=
  ⟨[[-8, -8, 4, 0, 4], [-6, -2, -6, 4, -8], [-4, 8, -8, -2, 2], [-2, 2, 8, -8, -6],
    [0, 0, 2, 6, 8], [2, 4, 0, -6, 6], [4, 6, 6, 8, -4], [6, -4, -2, 2, 0], [8, -6, -4, -4, -2]],
   isOLH_of_check (by decide +kernel)⟩

theorem hasOLH_11_8 : HasOLH 11 8 :=
  ⟨[[-10, -6, -10, 6, 2, 2, 2, 10], [-8, -2, 10, -6, -4, -4, 8, 0],
    [-6, 8, -2, -2, -6, 8, -8, -8], [-4, 10, 6, -4, 6, -2, -2, 8],
    [-2, 6, -6, 8, 4, -6, 4, -10], [0, -10, 4, 0, 0, 10, -6, -2],
    [2, -8, -4, -10, 8, -8, -4, -6], [4, -4, 8, 10, -2, 0, 6, -4],
    [6, 0, 0, 4, -10, -10, -10, 6], [8, 2, -8, -8, -8, 4, 10, 2],
    [10, 4, 2, 2, 10, 6, 0, 4]],
   isOLH_of_check (by decide +kernel)⟩

theorem hasOLH_12_8 : HasOLH 12 8 :=
  ⟨[[-11, -9, 9, 1, -11, 5, 1, -3], [-9, 11, -11, -3, 3, 1, 7, -1],
    [-7, 1, 5, 5, 9, -5, -11, 11], [-5, 5, 1, -5, -7, 7, 3, 5],
    [-3, -11, -3, -1, 11, -3, 11, 3], [-1, -7, -9, 9, -3, -7, -5, -11],
    [1, 3, 7, -9, 5, -1, -9, -5], [3, 7, -7, 7, -5, 3, -7, 1],
    [5, 9, 11, 3, -1, -11, 9, -7], [7, -3, -1, -7, 7, 11, -3, -9],
    [9, -5, -5, -11, -9, -9, -1, 9], [11, -1, 3, 11, 1, 9, 5, 7]],
   isOLH_of_check (by decide +kernel)⟩

end OLH
