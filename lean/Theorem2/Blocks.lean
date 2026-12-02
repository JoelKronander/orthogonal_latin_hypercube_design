import Theorem2.Proposition1
import Theorem2.FourBlocks
import Theorem5.Groups
import OLH.Entries

/-!
# The runs of a circulant block (Section 5, "Circulant blocks")

In a design of Proposition 1, two different runs of the block `(A, B)` have inner product
`P_a(s) + P_b(s) = −V·V`, and every run of the block has squared length `P_a(0) + P_b(0) = S − V·V`, where
`S` is the squared length of a column.  So two runs of the block are at squared distance `2S`
(`block_distance`), and the same holds for the block `(−Bᵀ, Aᵀ)`.  The statement is
`3 * sqdist = 2 n (n² − 1)`.  In a design from four circulant blocks (`four_circulant`) the same holds for each of the four blocks of
the Goethals–Seidel array, with `ρ` in place of `V·V` (`block_distance4`).
-/

namespace OLHCirc

open OLH

/-- The squared distance of two lists of the same length in terms of inner products. -/
theorem sqdist_eq : ∀ (u v : List ℤ), u.length = v.length →
    sqdist u v = dot u u + dot v v - 2 * dot u v
  | [], [], _ => by simp [sqdist, dot]
  | x :: us, y :: vs, h => by
      have ih := sqdist_eq us vs (by simpa using h)
      unfold sqdist at ih ⊢
      simp only [List.zipWith_cons_cons, dot]
      rw [ih]
      ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem pcc_zero (q : ℕ) (x : ℕ → ℤ) :
    pcc q x x 0 = ((List.range q).map (fun t => x t * x t)).sum := by
  unfold pcc
  congr 1
  apply List.map_congr_left
  intro t ht
  have ht' := List.mem_range.mp ht
  rw [Nat.add_zero, Nat.mod_eq_of_lt ht']

/-- The shift between two different rows of a block is between 1 and `q − 1`. -/
theorem shift_range {q i i' : ℕ} (hi : i < q) (hi' : i' < q) (hne : i ≠ i') :
    1 ≤ (q - i' + i) % q ∧ (q - i' + i) % q < q := by
  refine ⟨?_, Nat.mod_lt _ (by omega)⟩
  by_cases hle : i' ≤ i
  · have e : q - i' + i = (i - i') + q := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The inner product of two rows of the block `(A, B)`. -/
theorem dot_rowTop (q : ℕ) (a b : ℕ → ℤ) {i i' : ℕ} (hi : i < q) (hi' : i' < q) :
    dot (rowTop q a b i) (rowTop q a b i') =
      pcc q a a ((q - i' + i) % q) + pcc q b b ((q - i' + i) % q) := by
  unfold rowTop
  rw [dot_append _ _ _ _ (by simp), dot_map, dot_map]
  have e : ∀ (x y : ℕ → ℤ),
      ((List.range q).map (fun j => x ((j + q - i) % q) * y ((j + q - i') % q))).sum =
        pcc q x y ((q - i' + i) % q) := by
    intro x y
    have h := sum_ss q x y (e := q - i) (e' := q - i') (by omega) (by omega)
    have e0 : q - i' + q - (q - i) = q - i' + i := by omega
    rw [e0] at h
    rw [← h]
    congr 1
    apply List.map_congr_left
    intro j _
    have e1 : j + q - i = j + (q - i) := by omega
    have e2 : j + q - i' = j + (q - i') := by omega
    rw [e1, e2]
  rw [e a a, e b b]

/-- The inner product of two rows of the block `(−Bᵀ, Aᵀ)`. -/
theorem dot_rowMid (q : ℕ) (a b : ℕ → ℤ) {i i' : ℕ} (hi : i < q) (hi' : i' < q) :
    dot (rowMid q a b i) (rowMid q a b i') =
      pcc q b b ((i' + q - i) % q) + pcc q a a ((i' + q - i) % q) := by
  unfold rowMid
  rw [dot_append _ _ _ _ (by simp), dot_map, dot_map]
  have e : ∀ (x y : ℕ → ℤ),
      ((List.range q).map (fun j => x ((i + (q - j)) % q) * y ((i' + (q - j)) % q))).sum =
        pcc q x y ((i' + q - i) % q) := by
    intro x y
    rw [← sum_rr q x y hi hi']
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    have e1 : i + (q - j) = i + q - j := by omega
    have e2 : i' + (q - j) = i' + q - j := by omega
    rw [e1, e2]
  have e' : ((List.range q).map (fun j => -b ((i + (q - j)) % q) * -b ((i' + (q - j)) % q))).sum =
      ((List.range q).map (fun j => b ((i + (q - j)) % q) * b ((i' + (q - j)) % q))).sum := by
    congr 1
    apply List.map_congr_left
    intro j _
    exact neg_mul_neg _ _
  rw [e', e b b, e a a]

/-- **Circulant blocks, Proposition 1.**  Under conditions (i) and (ii) of Proposition 1, two different
runs of the block `(A, B)` are at squared distance `2S`, and so are two different runs of the block
`(−Bᵀ, Aᵀ)`. -/
theorem block_distance (q f : ℕ) (a b V : ℕ → ℤ)
    (h1 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range f).map V).Perm (levels (q + q + f)))
    (h2 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s = -((List.range f).map (fun r => V r * V r)).sum)
    {i i' : ℕ} (hi : i < q) (hi' : i' < q) (hne : i ≠ i') :
    3 * sqdist (rowTop q a b i) (rowTop q a b i') =
        2 * ((q + q + f : ℕ) : ℤ) * (((q + q + f : ℕ) : ℤ) ^ 2 - 1) ∧
      3 * sqdist (rowMid q a b i) (rowMid q a b i') =
        2 * ((q + q + f : ℕ) : ℤ) * (((q + q + f : ℕ) : ℤ) ^ 2 - 1) := by
  have h2all : ∀ s, 1 ≤ s → s < q →
      pcc q a a s + pcc q b b s = -((List.range f).map (fun r => V r * V r)).sum := by
    intro s hs1 hs
    by_cases hh : s ≤ q / 2
    · exact h2 s hs1 hh
    · rw [pac_symm q a hs1 hs, pac_symm q b hs1 hs]
      exact h2 (q - s) (by omega) (by omega)
  -- the squared length of a column
  have hS : ((List.range q).map (fun r => a r * a r)).sum + ((List.range q).map (fun r => b r * b r)).sum
      + ((List.range f).map (fun r => V r * V r)).sum = OLHDist.colN (q + q + f) := by
    have e1 := sq_perm h1
    rw [sq_append, sq_append, sq_map, sq_map, sq_map] at e1
    have e3 : ((List.range q).map (fun r => -b r * -b r)).sum =
        ((List.range q).map (fun r => b r * b r)).sum := by
      congr 1
      apply List.map_congr_left
      intro t _
      exact neg_mul_neg _ _
    rw [e3] at e1
    rw [e1]
    unfold sq OLHDist.colN
    rw [OLHDist.levels_eq, List.map_map, OLHDist.list_sum_range]
    rfl
  have h3 := OLHDist.three_colN (q + q + f)
  have hlenT : (rowTop q a b i).length = (rowTop q a b i').length := by simp [rowTop]
  have hlenM : (rowMid q a b i).length = (rowMid q a b i').length := by simp [rowMid]
  have hzero : ∀ j, j < q → (q - j + j) % q = 0 := by
    intro j hj
    have e : q - j + j = q := by omega
    rw [e, Nat.mod_self]
  have hzero' : ∀ j, j < q → (j + q - j) % q = 0 := by
    intro j hj
    have e : j + q - j = q := by omega
    rw [e, Nat.mod_self]
  constructor
  · obtain ⟨s1, s2⟩ := shift_range hi hi' hne
    rw [sqdist_eq _ _ hlenT, dot_rowTop q a b hi hi, dot_rowTop q a b hi' hi', dot_rowTop q a b hi hi',
      hzero i hi, hzero i' hi', pcc_zero, pcc_zero, h2all _ s1 s2]
    linarith
  · have hs : 1 ≤ (i' + q - i) % q ∧ (i' + q - i) % q < q := by
      have := shift_range hi' hi (Ne.symm hne)
      have e : q - i + i' = i' + q - i := by omega
      rw [e] at this
      exact this
    have hm : pcc q b b ((i' + q - i) % q) + pcc q a a ((i' + q - i) % q) =
        -((List.range f).map (fun r => V r * V r)).sum := by
      rw [add_comm]
      exact h2all _ hs.1 hs.2
    rw [sqdist_eq _ _ hlenM, dot_rowMid q a b hi hi, dot_rowMid q a b hi' hi', dot_rowMid q a b hi hi',
      hzero' i hi, hzero' i' hi', pcc_zero, pcc_zero, hm]
    linarith

/-- The first `q` runs of the design of Proposition 1 are the rows of the block `(A, B)`, and the next
`q` runs the rows of the block `(−Bᵀ, Aᵀ)`. -/
theorem tcb_rows (q f : ℕ) (a b V W : ℕ → ℤ) {i : ℕ} (hi : i < q) :
    (tcb q f a b V W).getD i [] = rowTop q a b i ∧
      (tcb q f a b V W).getD (q + i) [] = rowMid q a b i := by
  unfold tcb
  constructor
  · rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left (by simp [hi])]
    simp [hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp)]
    simp [hi]

/-! ## Four circulant blocks: the four blocks of the Goethals–Seidel array

A block read along a row at position `l` is a sequence read at one of three kinds of indices:
`(l + q - i) % q` for `A`, `(q - 1 - l + q - i) % q` for `BR, CR, DR`, and `(i + (l + 1)) % q` for
`BᵀR, CᵀR, DᵀR`. -/

section rowsums

variable (q : ℕ) (x y : ℕ → ℤ) {i i' : ℕ}

theorem rowsum_A (hi : i < q) (hi' : i' < q) :
    ((List.range q).map (fun l => x ((l + q - i) % q) * y ((l + q - i') % q))).sum =
      pcc q x y ((q - i' + i) % q) := by
  have h := sum_ss q x y (e := q - i) (e' := q - i') (by omega) (by omega)
  have e0 : q - i' + q - (q - i) = q - i' + i := by omega
  rw [e0] at h
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro j _
  have e1 : j + q - i = j + (q - i) := by omega
  have e2 : j + q - i' = j + (q - i') := by omega
  rw [e1, e2]

theorem rowsum_R (hi : i < q) (hi' : i' < q) :
    ((List.range q).map
      (fun l => x ((q - 1 - l + q - i) % q) * y ((q - 1 - l + q - i') % q))).sum =
      pcc q x y ((q - i' + i) % q) := by
  have h := sum_rr q x y (c := q - 1 - i) (c' := q - 1 - i') (by omega) (by omega)
  have e0 : q - 1 - i' + q - (q - 1 - i) = q - i' + i := by omega
  rw [e0] at h
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have e1 : q - 1 - j + q - i = q - 1 - i + q - j := by omega
  have e2 : q - 1 - j + q - i' = q - 1 - i' + q - j := by omega
  rw [e1, e2]

theorem rowsum_S (hi : i < q) (hi' : i' < q) :
    ((List.range q).map (fun l => x ((i + (l + 1)) % q) * y ((i' + (l + 1)) % q))).sum =
      pcc q x y ((i' + q - i) % q) := by
  have h := sum_ss q x y (e := i + 1) (e' := i' + 1) (by omega) (by omega)
  have e0 : i' + 1 + q - (i + 1) = i' + q - i := by omega
  rw [e0] at h
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro j _
  have e1 : i + (j + 1) = j + (i + 1) := by omega
  have e2 : i' + (j + 1) = j + (i' + 1) := by omega
  rw [e1, e2]

theorem pcc_neg_neg (s : ℕ) : pcc q (fun t => -x t) (fun t => -x t) s = pcc q x x s := by
  rw [pcc_neg_left, pcc_neg_right, neg_neg]

/-- The two shifts that occur between two different rows give the same autocorrelation. -/
theorem pcc_self_shift (hi : i < q) (hi' : i' < q) (hne : i ≠ i') :
    pcc q x x ((i' + q - i) % q) = pcc q x x ((q - i' + i) % q) := by
  have h1 := shift_range hi' hi (Ne.symm hne)
  have e : q - i + i' = i' + q - i := by omega
  rw [e] at h1
  rw [pac_symm q x h1.1 h1.2]
  congr 1
  rcases mod_cases (x := i' + q - i) (q := q) (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩ <;>
    rcases mod_cases (x := q - i' + i) (q := q) (by omega) with ⟨_, e4⟩ | ⟨_, e4⟩ <;>
    omega

/-- The inner product of two rows made of four pieces each. -/
theorem dot4 (f0 f1 f2 f3 g0 g1 g2 g3 : ℕ → ℤ) :
    dot ((List.range q).map f0 ++ (List.range q).map f1 ++ (List.range q).map f2 ++
          (List.range q).map f3)
        ((List.range q).map g0 ++ (List.range q).map g1 ++ (List.range q).map g2 ++
          (List.range q).map g3) =
      ((List.range q).map (fun r => f0 r * g0 r)).sum +
      ((List.range q).map (fun r => f1 r * g1 r)).sum +
      ((List.range q).map (fun r => f2 r * g2 r)).sum +
      ((List.range q).map (fun r => f3 r * g3 r)).sum := by
  rw [dot_append _ _ _ _ (by simp), dot_append _ _ _ _ (by simp), dot_append _ _ _ _ (by simp),
    dot_map, dot_map, dot_map, dot_map]

end rowsums

section blocks4

variable (q : ℕ) (a b c d : ℕ → ℤ) {i i' : ℕ}

theorem dot_gRow0 (hi : i < q) (hi' : i' < q) :
    dot (gRow0 q a b c d i) (gRow0 q a b c d i') =
      pcc q a a ((q - i' + i) % q) + pcc q b b ((q - i' + i) % q) +
        pcc q c c ((q - i' + i) % q) + pcc q d d ((q - i' + i) % q) := by
  unfold gRow0
  rw [dot4, rowsum_A q a a hi hi', rowsum_R q b b hi hi', rowsum_R q c c hi hi',
    rowsum_R q d d hi hi']

theorem dot_gRow1 (hi : i < q) (hi' : i' < q) :
    dot (gRow1 q a b c d i) (gRow1 q a b c d i') =
      pcc q b b ((q - i' + i) % q) + pcc q a a ((q - i' + i) % q) +
        pcc q d d ((i' + q - i) % q) + pcc q c c ((i' + q - i) % q) := by
  unfold gRow1
  rw [dot4, rowsum_R q (fun t => -b t) (fun t => -b t) hi hi', rowsum_A q a a hi hi',
    rowsum_S q d d hi hi', rowsum_S q (fun t => -c t) (fun t => -c t) hi hi', pcc_neg_neg,
    pcc_neg_neg]

theorem dot_gRow2 (hi : i < q) (hi' : i' < q) :
    dot (gRow2 q a b c d i) (gRow2 q a b c d i') =
      pcc q c c ((q - i' + i) % q) + pcc q d d ((i' + q - i) % q) +
        pcc q a a ((q - i' + i) % q) + pcc q b b ((i' + q - i) % q) := by
  unfold gRow2
  rw [dot4, rowsum_R q (fun t => -c t) (fun t => -c t) hi hi',
    rowsum_S q (fun t => -d t) (fun t => -d t) hi hi', rowsum_A q a a hi hi',
    rowsum_S q b b hi hi', pcc_neg_neg, pcc_neg_neg]

theorem dot_gRow3 (hi : i < q) (hi' : i' < q) :
    dot (gRow3 q a b c d i) (gRow3 q a b c d i') =
      pcc q d d ((q - i' + i) % q) + pcc q c c ((i' + q - i) % q) +
        pcc q b b ((i' + q - i) % q) + pcc q a a ((q - i' + i) % q) := by
  unfold gRow3
  rw [dot4, rowsum_R q (fun t => -d t) (fun t => -d t) hi hi', rowsum_S q c c hi hi',
    rowsum_S q (fun t => -b t) (fun t => -b t) hi hi', rowsum_A q a a hi hi', pcc_neg_neg,
    pcc_neg_neg]

end blocks4

/-- **Four circulant blocks.**  Under conditions (i) and (iii) of `four_circulant` and with
`ρ` the squared length of the first column of `K`, two different runs of the same block of the
Goethals–Seidel array are at squared distance `2S`. -/
theorem block_distance4 (q f z : ℕ) (a b c d k0 : ℕ → ℤ) (rho : ℤ)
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
        2 * ((q + q + q + q + f + z : ℕ) : ℤ) * (((q + q + q + q + f + z : ℕ) : ℤ) ^ 2 - 1) := by
  have h3all : ∀ s, 1 ≤ s → s < q →
      pcc q a a s + pcc q b b s + pcc q c c s + pcc q d d s = -rho := by
    intro s hs1 hs
    by_cases hh : s ≤ q / 2
    · exact h3 s hs1 hh
    · rw [pac_symm q a hs1 hs, pac_symm q b hs1 hs, pac_symm q c hs1 hs, pac_symm q d hs1 hs]
      exact h3 (q - s) (by omega) (by omega)
  have negsq : ∀ x : ℕ → ℤ, ((List.range q).map (fun r => -x r * -x r)).sum =
      ((List.range q).map (fun r => x r * x r)).sum := by
    intro x
    congr 1
    apply List.map_congr_left
    intro t _
    exact neg_mul_neg _ _
  -- the squared length of a column
  have hS : ((List.range q).map (fun r => a r * a r)).sum + ((List.range q).map (fun r => b r * b r)).sum
      + ((List.range q).map (fun r => c r * c r)).sum + ((List.range q).map (fun r => d r * d r)).sum
      + rho = OLHDist.colN (q + q + q + q + f + z) := by
    have e1 := sq_perm hp0
    rw [sq_append, sq_append, sq_append, sq_append, sq_append, sq_map, sq_map, sq_map, sq_map, sq_map,
      sq_map, negsq b, negsq c, negsq d, hk00] at e1
    have hz : ((List.range z).map (fun _ => (0 : ℤ) * 0)).sum = 0 := by simp
    rw [hz, add_zero] at e1
    rw [e1]
    unfold sq OLHDist.colN
    rw [OLHDist.levels_eq, List.map_map, OLHDist.list_sum_range]
    rfl
  have hcol := OLHDist.three_colN (q + q + q + q + f + z)
  obtain ⟨s1, s2⟩ := shift_range hi hi' hne
  have hoff := h3all _ s1 s2
  have hz1 : ∀ j, j < q → (q - j + j) % q = 0 := by
    intro j hj
    have e : q - j + j = q := by omega
    rw [e, Nat.mod_self]
  have hz2 : ∀ j, j < q → (j + q - j) % q = 0 := by
    intro j hj
    have e : j + q - j = q := by omega
    rw [e, Nat.mod_self]
  have sa := pcc_self_shift q a hi hi' hne
  have sb := pcc_self_shift q b hi hi' hne
  have sc := pcc_self_shift q c hi hi' hne
  have sd := pcc_self_shift q d hi hi' hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sqdist_eq _ _ (by simp [gRow0]), dot_gRow0 q a b c d hi hi, dot_gRow0 q a b c d hi' hi',
      dot_gRow0 q a b c d hi hi', hz1 i hi, hz1 i' hi', pcc_zero, pcc_zero, pcc_zero, pcc_zero]
    linarith
  · rw [sqdist_eq _ _ (by simp [gRow1]), dot_gRow1 q a b c d hi hi, dot_gRow1 q a b c d hi' hi',
      dot_gRow1 q a b c d hi hi', hz1 i hi, hz1 i' hi', hz2 i hi, hz2 i' hi', pcc_zero, pcc_zero,
      pcc_zero, pcc_zero, sc, sd]
    linarith
  · rw [sqdist_eq _ _ (by simp [gRow2]), dot_gRow2 q a b c d hi hi, dot_gRow2 q a b c d hi' hi',
      dot_gRow2 q a b c d hi hi', hz1 i hi, hz1 i' hi', hz2 i hi, hz2 i' hi', pcc_zero, pcc_zero,
      pcc_zero, pcc_zero, sb, sd]
    linarith
  · rw [sqdist_eq _ _ (by simp [gRow3]), dot_gRow3 q a b c d hi hi, dot_gRow3 q a b c d hi' hi',
      dot_gRow3 q a b c d hi hi', hz1 i hi, hz1 i' hi', hz2 i hi, hz2 i' hi', pcc_zero, pcc_zero,
      pcc_zero, pcc_zero, sb, sc]
    linarith

end OLHCirc
