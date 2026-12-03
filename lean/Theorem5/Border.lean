import Theorem2.Proposition1
import Theorem5.Bound

/-!
# Designs of Proposition 1 with the border of two rows attain the bound of Theorem 5

Let `X` be a design of Proposition 1 with `n = 2q + 2` runs whose border rows are `(u, r)` and `(r, −u)`.
Every column of `X` sums to zero, and a column of a circulant block contains every entry of its first
row once, so `Σ a − Σ b + u + r = 0` and `Σ a + Σ b + r − u = 0`.  Hence `Σ a = −r` and `Σ b = u`
(`border_sums`).  So every column sums to zero on the first `q` runs together with the second border run,
and on the next `q` runs together with the first border run.  By Theorem 5 two runs of the same class
are at squared distance `2S`, and two runs of different classes at `2(n − 2)S/n`
(`border_two_distances`): the design attains the bound.
-/

open Finset

namespace OLHCirc

open OLH OLHDist

/-- The class of run `i`: the first `q` runs and the second border run are class 0, the next `q` runs
and the first border run are class 1. -/
def borderClass (q i : ℕ) : ℕ :=
  if i < q then 0 else if i < q + q then 1 else if i = q + q then 1 else 0

theorem borderClass_top {q i : ℕ} (hi : i < q) : borderClass q i = 0 := by
  simp [borderClass, hi]

theorem borderClass_mid {q i : ℕ} (hi : i < q) : borderClass q (q + i) = 1 := by
  unfold borderClass; split_ifs <;> omega

theorem borderClass_first (q : ℕ) : borderClass q (q + q) = 1 := by
  unfold borderClass; split_ifs <;> omega

theorem borderClass_second (q : ℕ) : borderClass q (q + q + 1) = 0 := by
  unfold borderClass; split_ifs <;> omega

theorem borderClass_cases (q i : ℕ) : borderClass q i = 0 ∨ borderClass q i = 1 := by
  unfold borderClass; split_ifs <;> simp

/-- A sum over the runs, split into the two blocks and the two border runs. -/
theorem sum_range_split (q : ℕ) (F : ℕ → ℤ) :
    ∑ j ∈ range (q + q + 2), F j =
      ∑ j ∈ range q, F j + ∑ j ∈ range q, F (q + j) + F (q + q) + F (q + q + 1) := by
  rw [show q + q + 2 = q + q + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_add]

/-- A sum over the runs of the class `c`. -/
theorem class_sum (q c : ℕ) (F : ℕ → ℤ) :
    ∑ j ∈ range (q + q + 2), (if borderClass q j = c then F j else 0) =
      (if 0 = c then ∑ j ∈ range q, F j else 0) + (if 1 = c then ∑ j ∈ range q, F (q + j) else 0)
        + (if 1 = c then F (q + q) else 0) + (if 0 = c then F (q + q + 1) else 0) := by
  have e1 : ∑ j ∈ range q, (if borderClass q j = c then F j else 0) =
      if 0 = c then ∑ j ∈ range q, F j else 0 := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [borderClass_top (Finset.mem_range.mp hj)] :
      ∀ j ∈ range q, (if borderClass q j = c then F j else 0) = if 0 = c then F j else 0)]
    split_ifs <;> simp
  have e2 : ∑ j ∈ range q, (if borderClass q (q + j) = c then F (q + j) else 0) =
      if 1 = c then ∑ j ∈ range q, F (q + j) else 0 := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [borderClass_mid (Finset.mem_range.mp hj)] :
      ∀ j ∈ range q, (if borderClass q (q + j) = c then F (q + j) else 0) =
        if 1 = c then F (q + j) else 0)]
    split_ifs <;> simp
  rw [sum_range_split q (fun j => if borderClass q j = c then F j else 0), e1, e2,
    borderClass_first, borderClass_second]

/-! ## The entries of the design -/

theorem tcb_border (q f : ℕ) (a b V W : ℕ → ℤ) {r : ℕ} (hr : r < f) :
    (tcb q f a b V W).getD (q + q + r) [] = rowBorder q V W r := by
  unfold tcb
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [hr]

section entries

variable (q f : ℕ) (a b V W : ℕ → ℤ) {i l r : ℕ}

theorem ent_top_left (hi : i < q) (hl : l < q) :
    ent (tcb q f a b V W) i l = a ((l + q - i) % q) := by
  unfold ent; rw [(tcb_rows q f a b V W hi).1]; exact getD_left q _ _ hl

theorem ent_top_right (hi : i < q) (hl : l < q) :
    ent (tcb q f a b V W) i (q + l) = b ((l + q - i) % q) := by
  unfold ent; rw [(tcb_rows q f a b V W hi).1]; exact getD_right q _ _ hl

theorem ent_mid_left (hi : i < q) (hl : l < q) :
    ent (tcb q f a b V W) (q + i) l = -b ((i + (q - l)) % q) := by
  unfold ent; rw [(tcb_rows q f a b V W hi).2]; exact getD_left q _ _ hl

theorem ent_mid_right (hi : i < q) (hl : l < q) :
    ent (tcb q f a b V W) (q + i) (q + l) = a ((i + (q - l)) % q) := by
  unfold ent; rw [(tcb_rows q f a b V W hi).2]; exact getD_right q _ _ hl

theorem ent_border_left (hr : r < f) (hl : l < q) :
    ent (tcb q f a b V W) (q + q + r) l = V r := by
  unfold ent; rw [tcb_border q f a b V W hr]; exact getD_left q _ _ hl

theorem ent_border_right (hr : r < f) (hl : l < q) :
    ent (tcb q f a b V W) (q + q + r) (q + l) = W r := by
  unfold ent; rw [tcb_border q f a b V W hr]; exact getD_right q _ _ hl

end entries

/-! ## The sums of the two sequences -/

theorem sum_refl (q : ℕ) (x : ℕ → ℤ) {l : ℕ} (hl : l < q) :
    ∑ i ∈ range q, x ((l + q - i) % q) = ∑ t ∈ range q, x t := by
  rw [← list_sum_range, ← list_sum_range]
  exact sum_reindex (refl_perm q l hl) x

theorem sum_shift (q : ℕ) (x : ℕ → ℤ) {l : ℕ} (hl : l < q) :
    ∑ i ∈ range q, x ((i + (q - l)) % q) = ∑ t ∈ range q, x t := by
  rw [← list_sum_range, ← list_sum_range]
  exact sum_reindex (shift_perm q (q - l) (by omega)) x

theorem levels_sum (n : ℕ) : (levels n).sum = 0 := by
  unfold levels
  rw [list_sum_range, sum_levels]
  ring

/-- With the border rows `(u, r)` and `(r, −u)`, that is, `V = (u, r)` and `W = (r, −u)`: `Σ a = −r` and
`Σ b = u`. -/
theorem border_sums (q : ℕ) (a b V W : ℕ → ℤ)
    (h1 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range 2).map V).Perm (levels (q + q + 2)))
    (h1' : ((List.range q).map a ++ (List.range q).map b ++
      (List.range 2).map W).Perm (levels (q + q + 2)))
    (hW0 : W 0 = V 1) (hW1 : W 1 = -V 0) :
    ∑ t ∈ range q, a t = -V 1 ∧ ∑ t ∈ range q, b t = V 0 := by
  have s1 := h1.sum_eq
  have s2 := h1'.sum_eq
  have eV : ((List.range 2).map V).sum = V 0 + V 1 := by simp [List.range_succ]
  have eW : ((List.range 2).map W).sum = W 0 + W 1 := by simp [List.range_succ]
  rw [levels_sum, List.sum_append, List.sum_append, list_sum_range q a,
    sum_map_neg (List.range q) b, list_sum_range q b, eV] at s1
  rw [levels_sum, List.sum_append, List.sum_append, list_sum_range q a, list_sum_range q b, eW,
    hW0, hW1] at s2
  constructor <;> linarith

/-! ## The two distances -/

/-- **A design of Proposition 1 with the border rows `(u, r)` and `(r, −u)` attains the bound of
Theorem 5.**  Under conditions (i) and (ii) of Proposition 1 with `V = (u, r)` and `W = (r, −u)`, two
runs of the same class are at squared distance `2S`, and two runs of different classes at
`2(n − 2)S/n`.  (`3 d = 2n(n² − 1)` is `d = 2S`, and `3 d = 2(n − 2)(n² − 1)` is `d = 2(n − 2)S/n`.) -/
theorem border_two_distances (q : ℕ) (a b V W : ℕ → ℤ)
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
          2 * ((q + q : ℕ) : ℤ) * (((q + q + 2 : ℕ) : ℤ) ^ 2 - 1)) := by
  have h3 : ((List.range 2).map (fun r => V r * W r)).sum = 0 := by
    simp [List.range_succ, hW0, hW1]; ring
  have hX := two_circulant q 2 a b V W h1 h1' h2 h3
  obtain ⟨ha, hb⟩ := border_sums q a b V W h1 h1' hW0 hW1
  refine two_distances_fun (q + q + 2) (q + q) (q + 1) (tcb q 2 a b V W) (borderClass q) hX
    (by omega) (by omega) (by push_cast; ring) ?_ ?_
  · intro i _
    rw [class_sum q (borderClass q i) (fun _ => 1)]
    rcases borderClass_cases q i with h | h <;> rw [h] <;> simp
  · intro l hl i _
    have hl2 := Finset.mem_range.mp hl
    rw [class_sum q (borderClass q i) (fun j => ent (tcb q 2 a b V W) j l)]
    rcases Nat.lt_or_ge l q with hlq | hlq
    · have P1 : ∑ j ∈ range q, ent (tcb q 2 a b V W) j l = -V 1 := by
        rw [Finset.sum_congr rfl (fun j hj =>
          ent_top_left q 2 a b V W (Finset.mem_range.mp hj) hlq), sum_refl q a hlq, ha]
      have P2 : ∑ j ∈ range q, ent (tcb q 2 a b V W) (q + j) l = -V 0 := by
        rw [Finset.sum_congr rfl (fun j hj =>
          ent_mid_left q 2 a b V W (Finset.mem_range.mp hj) hlq), Finset.sum_neg_distrib,
          sum_shift q b hlq, hb]
      have P3 : ent (tcb q 2 a b V W) (q + q) l = V 0 :=
        ent_border_left q 2 a b V W (r := 0) (by norm_num) hlq
      have P4 : ent (tcb q 2 a b V W) (q + q + 1) l = V 1 :=
        ent_border_left q 2 a b V W (r := 1) (by norm_num) hlq
      rcases borderClass_cases q i with h | h <;> rw [h] <;> simp [P1, P2, P3, P4]
    · obtain ⟨l', rfl⟩ : ∃ l', l = q + l' := ⟨l - q, by omega⟩
      have hl' : l' < q := by omega
      have P1 : ∑ j ∈ range q, ent (tcb q 2 a b V W) j (q + l') = V 0 := by
        rw [Finset.sum_congr rfl (fun j hj =>
          ent_top_right q 2 a b V W (Finset.mem_range.mp hj) hl'), sum_refl q b hl', hb]
      have P2 : ∑ j ∈ range q, ent (tcb q 2 a b V W) (q + j) (q + l') = -V 1 := by
        rw [Finset.sum_congr rfl (fun j hj =>
          ent_mid_right q 2 a b V W (Finset.mem_range.mp hj) hl'), sum_shift q a hl', ha]
      have P3 : ent (tcb q 2 a b V W) (q + q) (q + l') = V 1 := by
        rw [← hW0]; exact ent_border_right q 2 a b V W (r := 0) (by norm_num) hl'
      have P4 : ent (tcb q 2 a b V W) (q + q + 1) (q + l') = -V 0 := by
        rw [← hW1]; exact ent_border_right q 2 a b V W (r := 1) (by norm_num) hl'
      rcases borderClass_cases q i with h | h <;> rw [h] <;> simp [P1, P2, P3, P4]

end OLHCirc
