import Theorem5.General

/-!
# Theorem 5: designs with `n − 2` columns have two parts

Let `n` be even and not divisible by 3, and let `A = (n² − 1)/3` be squarefree.  Then the runs of every
orthogonal Latin hypercube with `n` runs and `n − 2` columns split into two halves on which every
column sums to zero (`two_classes_olh`), so the design attains the bound of Theorem 4
(`two_classes_far`).

This is the case `h = 1` of Proposition 4 (`Theorem5/General.lean`).  The odd integers `z_i` of that
proposition have `Σ z_i² = n`, so every `z_i` is `1` or `−1`; and `Σ z_i = 0`, so half of them are `1`
(`signs_of_squarefree`).  The vector `z` is orthogonal to the columns, so every column sums to zero on
the runs of either sign, and Theorem 4 gives the distances and the inner products.
-/

open Finset

namespace OLHDist

section main

variable (k : ℕ) (x : ℕ → ℕ → ℤ) (A : ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then ((k : ℤ) + 2) * A else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0)

include horth hsum in
/-- **Two parts, for an integer array.**  Let `x` have `n = k + 2` rows and `k` columns, with `k`
even, all entries odd, the columns mutually orthogonal with squared length `n A` and sum zero, and let
`A` be odd and squarefree.  Then there are signs `e i = ±1`, half of each, such that every column
sums to zero against `e`, and every row has squared length `k A`.  This is `structure_of_array` with
`d = A` and `h = 1`: the odd integers `z i` have squares that sum to `n`, so each square is 1. -/
theorem signs_of_squarefree (hk : k % 2 = 0) (hApos : 0 < A) (hAodd : A % 2 = 1)
    (hsf : Squarefree A) (hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, x i l % 2 = 1) :
    ∃ e : ℕ → ℤ, (∀ i ∈ range (k + 2), e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range (k + 2), e i = 0 ∧
      (∀ l ∈ range k, ∑ i ∈ range (k + 2), e i * x i l = 0) ∧
      ∀ i ∈ range (k + 2), ∑ l ∈ range k, x i l * x i l = (k : ℤ) * A := by
  obtain ⟨z, hzodd, hz0, hzz, hzx, hB⟩ :=
    structure_of_array k x A horth hsum hk hApos hAodd A 1 hsf hApos (by norm_num) (by ring) hodd
  -- the square of an odd integer is at least 1
  have hge : ∀ i ∈ range (k + 2), 0 ≤ z i * z i - 1 := by
    intro i hi
    have h := hzodd i hi
    have hne : z i ≠ 0 := by
      intro h0
      rw [h0] at h
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [mul_self_nonneg (z i + 1)]
    · nlinarith [mul_self_nonneg (z i - 1)]
  -- the squares sum to `n`, so each of them is 1
  have hs : ∑ i ∈ range (k + 2), (z i * z i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hzz, Finset.sum_const, card_range]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hone : ∀ i ∈ range (k + 2), z i * z i = 1 := by
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hs i hi
    linarith
  refine ⟨z, fun i hi => mul_self_eq_one_iff.mp (hone i hi), hz0, hzx, ?_⟩
  intro i hi
  have h := hB i hi i hi
  unfold B at h
  rw [hone i hi] at h
  simp only [↓reduceIte] at h
  linarith

end main

/-! ## From the signs to the two parts -/

section classes

variable (n : ℕ) (e : ℕ → ℤ)

/-- The part of a row: 0 for the sign `+1` and 1 for the sign `-1`. -/
def grpOf (i : ℕ) : ℕ := if e i = 1 then 0 else 1

theorem two_mul_ite (he : ∀ i ∈ range n, e i = 1 ∨ e i = -1) (i j : ℕ) (hi : i ∈ range n)
    (hj : j ∈ range n) (a : ℤ) :
    2 * (if grpOf e j = grpOf e i then a else 0) = (1 + e i * e j) * a := by
  unfold grpOf
  rcases he i hi with h | h <;> rcases he j hj with h' | h' <;> simp [h, h']

theorem grp_size (he : ∀ i ∈ range n, e i = 1 ∨ e i = -1) (h0 : ∑ i ∈ range n, e i = 0)
    (s : ℕ) (hs : 2 * s = n) :
    ∀ i ∈ range n, ∑ j ∈ range n, (if grpOf e j = grpOf e i then (1 : ℤ) else 0) = s := by
  intro i hi
  have h2 : 2 * ∑ j ∈ range n, (if grpOf e j = grpOf e i then (1 : ℤ) else 0) = n := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j hj => two_mul_ite n e he i j hi hj 1)]
    simp only [mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, h0, Finset.sum_const, card_range]
    simp
  have h3 : (n : ℤ) = 2 * s := by exact_mod_cast hs.symm
  linarith

theorem grp_sum (he : ∀ i ∈ range n, e i = 1 ∨ e i = -1) (y : ℕ → ℤ)
    (hy : ∑ j ∈ range n, y j = 0) (hey : ∑ j ∈ range n, e j * y j = 0) :
    ∀ i ∈ range n, ∑ j ∈ range n, (if grpOf e j = grpOf e i then y j else 0) = 0 := by
  intro i hi
  have h2 : 2 * ∑ j ∈ range n, (if grpOf e j = grpOf e i then y j else 0) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j hj => two_mul_ite n e he i j hi hj (y j))]
    have e1 : ∀ j, (1 + e i * e j) * y j = y j + e i * (e j * y j) := fun j => by ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, hy, hey]
    simp
  linarith

end classes

/-! ## Orthogonal Latin hypercubes with `n - 2` columns -/

/-- **Two parts.**  Let `n ≥ 4` be even and not divisible by 3, and let `(n² − 1)/3` be squarefree.
Then the runs of every orthogonal Latin hypercube with `n` runs and `n − 2` columns carry signs
`e i = ±1`, half of each, such that

* every column sums to zero against the signs, so it sums to zero on the runs of either sign;
* every run has squared length `(n − 2)(n² − 1)/3`;
* two runs with the same sign are at squared distance `2S` and have inner product `−2(n² − 1)/3`;
* two runs with different signs are at squared distance `2S(n − 2)/n` and are orthogonal.

Here `S = n(n² − 1)/3` is the squared length of a column. -/
theorem two_classes_olh {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : OLH.IsOLH n (n - 2) rows) :
    ∃ e : ℕ → ℤ, (∀ i, i < n → e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range n, e i = 0 ∧
      (∀ l, l < n - 2 → ∑ i ∈ range n, e i * ent rows i l = 0) ∧
      (∀ i, i < n →
        3 * ∑ l ∈ range (n - 2), ent rows i l * ent rows i l = ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 1)) ∧
      ∀ i j, i < n → j < n → i ≠ j →
        (e i = e j →
          3 * OLH.sqdist (rows.getD i []) (rows.getD j []) = 2 * n * ((n : ℤ) ^ 2 - 1) ∧
          3 * ∑ l ∈ range (n - 2), ent rows i l * ent rows j l = -2 * ((n : ℤ) ^ 2 - 1)) ∧
        (e i ≠ e j →
          3 * OLH.sqdist (rows.getD i []) (rows.getD j [])
            = 2 * ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 1) ∧
          ∑ l ∈ range (n - 2), ent rows i l * ent rows j l = 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at h ⊢
  have hk : k % 2 = 0 := by omega
  have h16 : 16 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul hn hn
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (k + 2) * (k + 2) - 1 = 3 * a := by
    have hm := Nat.mul_mod (k + 2) (k + 2) 3
    have h3' : (k + 2) % 3 = 1 ∨ (k + 2) % 3 = 2 := by omega
    have h1 : ((k + 2) * (k + 2)) % 3 = 1 := by
      rcases h3' with e | e <;> rw [e] at hm <;> omega
    exact ⟨((k + 2) * (k + 2) - 1) / 3, by omega⟩
  have hdiv : ((k + 2) * (k + 2) - 1) / 3 = a := by omega
  rw [hdiv] at hsf
  have haZ : 3 * (a : ℤ) = ((k : ℤ) + 2) ^ 2 - 1 := by
    have e1 : ((3 * a : ℕ) : ℤ) = (((k + 2) * (k + 2) - 1 : ℕ) : ℤ) := by rw [ha]
    rw [Nat.cast_sub (by omega)] at e1
    push_cast at e1
    linarith
  have h3c := three_colN (k + 2)
  push_cast at h3c
  have hcolN : colN (k + 2) = ((k : ℤ) + 2) * a := by
    have e1 : ((k : ℤ) + 2) * (3 * a) = ((k : ℤ) + 2) * (((k : ℤ) + 2) ^ 2 - 1) := by rw [haZ]
    linarith
  have horth' : ∀ l ∈ range k, ∀ l' ∈ range k,
      ∑ i ∈ range (k + 2), ent rows i l * ent rows i l'
        = if l = l' then ((k : ℤ) + 2) * a else 0 := by
    intro l hl l' hl'
    rw [olh_orth h l hl l' hl', hcolN]
  have hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, ent rows i l % 2 = 1 := by
    intro i hi l hl
    have he := (ent_eq h (j := l) (u := i) (mem_range.mp hl) (mem_range.mp hi)).1
    rw [he]
    push_cast
    omega
  have hApos : (0 : ℤ) < a := by
    have : 0 < a := by omega
    exact_mod_cast this
  have hAodd : (a : ℤ) % 2 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, k + 2 = 2 * m := ⟨(k + 2) / 2, by omega⟩
    have e1 : (k + 2) * (k + 2) = 4 * (m * m) := by rw [hm]; ring
    rw [e1] at ha
    generalize m * m = q at ha
    omega
  obtain ⟨e, he, he0, hex, hlen⟩ := signs_of_squarefree k (ent rows) (a : ℤ) horth' (olh_sum h) hk
    hApos hAodd (Int.squarefree_natCast.mpr hsf) hodd
  have hBii : ∀ i, i < k + 2 → B k (ent rows) i i = (k : ℤ) * a :=
    fun i hi => hlen i (mem_range.mpr hi)
  refine ⟨e, fun i hi => he i (mem_range.mpr hi), he0, fun l hl => hex l (mem_range.mpr hl), ?_, ?_⟩
  · intro i hi
    have hb := hBii i hi
    unfold B at hb
    rw [hb]
    push_cast
    linear_combination (k : ℤ) * haZ
  have hs := grp_size (k + 2) e he he0 (k / 2 + 1) (by omega)
  have hg : ∀ l ∈ range k, ∀ i ∈ range (k + 2),
      ∑ j ∈ range (k + 2), (if grpOf e j = grpOf e i then ent rows j l else 0) = 0 :=
    fun l hl => grp_sum (k + 2) e he (fun j => ent rows j l) (olh_sum h l hl) (hex l hl)
  have hN := colN_pos (k + 2) (by omega)
  have htd := two_distances (k + 2) k (ent rows) (colN (k + 2)) (olh_orth h) (grpOf e) (k / 2 + 1)
    hs hg hN (by omega) (by push_cast; omega)
  intro i j hi hj hij
  have hij' := htd i (mem_range.mpr hi) j (mem_range.mpr hj) hij
  have hEq := E_eq k (ent rows) i j
  have hni := hBii i hi
  have hnj := hBii j hj
  rw [olh_sqdist h i j hi hj]
  have hgrp : grpOf e i = grpOf e j ↔ e i = e j := by
    unfold grpOf
    rcases he i (mem_range.mpr hi) with a1 | a1 <;> rcases he j (mem_range.mpr hj) with a2 | a2 <;>
      simp [a1, a2]
  have hn0 : ((k : ℤ) + 2) ≠ 0 := by positivity
  change (e i = e j → 3 * E k (ent rows) i j = _ ∧ 3 * B k (ent rows) i j = _) ∧
    (e i ≠ e j → 3 * E k (ent rows) i j = _ ∧ B k (ent rows) i j = 0)
  constructor
  · intro hl
    have hE := hij'.1 (hgrp.mpr hl)
    have hb : 2 * B k (ent rows) i j = -4 * a := by
      linear_combination hEq + hni + hnj - hE - 2 * hcolN
    constructor
    · rw [hE]
      push_cast
      linarith
    · push_cast
      linarith
  · intro hl
    have hE := hij'.2 (fun hh => hl (hgrp.mp hh))
    push_cast at hE
    have hE2 : E k (ent rows) i j = 2 * k * a := by
      apply mul_left_cancel₀ hn0
      rw [hE, hcolN]
      ring
    constructor
    · rw [hE2]
      push_cast
      linear_combination (2 * (k : ℤ)) * haZ
    · linarith

/-- Under the hypotheses of `two_classes_olh` no two runs are closer than the bound of Theorem 4, so
the design attains the bound. -/
theorem two_classes_far {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : OLH.IsOLH n (n - 2) rows) :
    ∀ i j, i < n → j < n → i ≠ j →
      2 * ((n - 2 : ℕ) : ℤ) * ((n : ℤ) ^ 2 - 1)
        ≤ 3 * OLH.sqdist (rows.getD i []) (rows.getD j []) := by
  obtain ⟨e, -, -, -, -, hd⟩ := two_classes_olh hn h2 h3 hsf h
  intro i j hi hj hij
  have hc : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hn1 : (0 : ℤ) ≤ (n : ℤ) ^ 2 - 1 := by
    have : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  rw [hc]
  by_cases hl : e i = e j
  · rw [((hd i j hi hj hij).1 hl).1]
    nlinarith
  · rw [((hd i j hi hj hij).2 hl).1]

end OLHDist
