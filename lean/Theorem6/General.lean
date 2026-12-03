import Theorem6.TwoClasses

/-!
# Proposition 4: designs with `n − 2` columns without the squarefree condition

Let `n` be even and `(n² − 1)/3 = A = d h²` with `d` squarefree.  The proof of Theorem 6 shows, without
using that `A` is squarefree, that `A t_i` is a perfect square for every run `i`, where
`t_i = (n − 1) A − |x_i|²` (`isSquare_A_tt`).  So `t_i = d m_i²` with an integer `m_i > 0`, and
with the vector `w` of that proof `z_i = c w_i` is `± m_i` for one rational number `c`
(`structure_of_array`).  The resolution of the identity (`gram_identity`) then gives all inner products
of the runs:

`x_i · x_j = S δ_ij − A − d z_i z_j`,   with `z_i` odd, `Σ z_i = 0`, `Σ z_i² = n h²`.

Hence two runs are at squared distance `2S − d (z_i − z_j)²` (`general_structure_olh`), and the design
either attains the bound of Theorem 5 or has two runs at squared distance at most `2S − d (2h + 2)²`
(`gap_olh`).  For `h = 1` only the first case is left, which is Theorem 6.
-/

open Finset

namespace OLHDist

section general

variable (k : ℕ) (x : ℕ → ℕ → ℤ) (A : ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then ((k : ℤ) + 2) * A else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0)

include horth hsum in
/-- **The inner products of the rows, for an integer array.**  Let `x` have `n = k + 2` rows and `k`
columns, with `k` even, all entries odd, the columns mutually orthogonal with squared length `n A` and
sum zero, and let `A = d h²` be odd with `d` squarefree.  Then there are odd integers `z i` with sum
zero and `Σ z_i² = n h²`, orthogonal to the columns, such that the rows `i` and `j` have inner product
`n A δ_ij − A − d z_i z_j`. -/
theorem structure_of_array (hk : k % 2 = 0) (hApos : 0 < A) (hAodd : A % 2 = 1)
    (d h : ℤ) (hd : Squarefree d) (hdpos : 0 < d) (hhpos : 0 < h) (hAdh : A = d * h ^ 2)
    (hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, x i l % 2 = 1) :
    ∃ z : ℕ → ℤ, (∀ i ∈ range (k + 2), z i % 2 = 1) ∧ ∑ i ∈ range (k + 2), z i = 0 ∧
      ∑ i ∈ range (k + 2), z i * z i = ((k : ℤ) + 2) * h ^ 2 ∧
      (∀ l ∈ range k, ∑ i ∈ range (k + 2), z i * x i l = 0) ∧
      ∀ i ∈ range (k + 2), ∀ j ∈ range (k + 2),
        B k x i j = (if i = j then ((k : ℤ) + 2) * A else 0) - A - d * (z i * z j) := by
  obtain ⟨w, ⟨j0, hj0, hwj0⟩, hw0, hwx⟩ := exists_kernel k x
  have hWpos : 0 < wN k w := by
    unfold wN
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (w i)) ⟨j0, hj0, mul_self_pos.mpr hwj0⟩
  have hW : wN k w ≠ 0 := ne_of_gt hWpos
  have hA : A ≠ 0 := ne_of_gt hApos
  have hk2 : (0 : ℤ) < (k : ℤ) + 2 := by positivity
  -- every t_i is d times the square of a positive integer
  have hm : ∀ i ∈ range (k + 2), ∃ m : ℤ, 0 < m ∧ tt k x A i = d * m ^ 2 := by
    intro i hi
    have hsq := isSquare_A_tt k x A w horth hsum hw0 hwx hk hA hW i (mem_range.mp hi)
    have hsq2 : IsSquare (d * tt k x A i) := by
      obtain ⟨c, hc⟩ := hsq
      generalize tt k x A i = T at hc ⊢
      refine isSquare_of_sq_mul (ne_of_gt hhpos) (c := c) ?_
      rw [pow_two c, ← hc, hAdh]
      ring
    obtain ⟨u, hu⟩ := hd.dvd_of_isSquare_mul hsq2
    have hsq3 : IsSquare u := by
      obtain ⟨c, hc⟩ := hsq2
      refine isSquare_of_sq_mul (ne_of_gt hdpos) (c := c) ?_
      rw [pow_two c, ← hc, hu]
      ring
    obtain ⟨m0, hm0⟩ := hsq3
    have hodd_t := tt_odd k x A hk hAodd i (hodd i hi)
    have hm0ne : m0 ≠ 0 := by
      rintro rfl
      rw [hu, hm0] at hodd_t
      simp at hodd_t
    refine ⟨|m0|, abs_pos.mpr hm0ne, ?_⟩
    rw [hu, hm0, sq_abs]
    ring
  choose! m hm using hm
  have h0 : (0 : ℕ) ∈ range (k + 2) := mem_range.mpr (by omega)
  have hWt : ∀ i ∈ range (k + 2), wN k w * (d * m i ^ 2) = ((k : ℤ) + 2) * A * (w i * w i) := by
    intro i hi
    rw [← (hm i hi).2]
    exact wN_mul_tt k x A w horth hsum hw0 hwx hA hW i (mem_range.mp hi)
  have hw0ne : w 0 ≠ 0 := by
    intro hz
    have h1 := hWt 0 h0
    rw [hz] at h1
    have hpos : 0 < wN k w * (d * m 0 ^ 2) := mul_pos hWpos (mul_pos hdpos (pow_pos (hm 0 h0).1 2))
    linarith
  -- the rational factor c with c² W d = n A
  have hw0q : (w 0 : ℚ) ≠ 0 := by exact_mod_cast hw0ne
  have hWq : ((wN k w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hW
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
  have hk2q : (((k : ℤ) + 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hk2)
  have hWtq : ∀ i ∈ range (k + 2), ((wN k w : ℤ) : ℚ) * ((d : ℚ) * (m i : ℚ) ^ 2)
      = (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * ((w i : ℚ) * (w i : ℚ)) := by
    intro i hi
    exact_mod_cast hWt i hi
  obtain ⟨c, hc2⟩ : ∃ c : ℚ, c ^ 2 * ((wN k w : ℤ) : ℚ) * (d : ℚ)
      = (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) := by
    refine ⟨(m 0 : ℚ) / (w 0 : ℚ), ?_⟩
    have h1 := hWtq 0 h0
    field_simp
    linarith
  have hcw : ∀ i ∈ range (k + 2), (c * (w i : ℚ)) * (c * (w i : ℚ)) = (m i : ℚ) * (m i : ℚ) := by
    intro i hi
    have hq := hWtq i hi
    have h1 : ((wN k w : ℤ) : ℚ) * (d : ℚ) * ((c * (w i : ℚ)) * (c * (w i : ℚ)))
        = ((wN k w : ℤ) : ℚ) * (d : ℚ) * ((m i : ℚ) * (m i : ℚ)) := by
      linear_combination ((w i : ℚ) * (w i : ℚ)) * hc2 - hq
    exact mul_left_cancel₀ (mul_ne_zero hWq hdq) h1
  -- the integers z_i = c w_i = ± m_i
  let z : ℕ → ℤ := fun i => if c * (w i : ℚ) = (m i : ℚ) then m i else -m i
  have hz : ∀ i ∈ range (k + 2), ((z i : ℤ) : ℚ) = c * (w i : ℚ) := by
    intro i hi
    simp only [z]
    split_ifs with h'
    · exact h'.symm
    · rcases mul_self_eq_mul_self_iff.mp (hcw i hi) with h1 | h1
      · exact absurd h1 h'
      · push_cast
        exact h1.symm
  have hzz : ∀ i, z i * z i = m i ^ 2 := by
    intro i
    simp only [z]
    split_ifs <;> ring
  have hmodd : ∀ i ∈ range (k + 2), m i % 2 = 1 := by
    intro i hi
    have hodd_t := tt_odd k x A hk hAodd i (hodd i hi)
    rw [(hm i hi).2] at hodd_t
    rcases Int.emod_two_eq_zero_or_one (m i) with h1 | h1
    · obtain ⟨q, hq⟩ : ∃ q : ℤ, m i = 2 * q := ⟨m i / 2, by omega⟩
      have e : d * m i ^ 2 = 2 * (2 * d * q * q) := by rw [hq]; ring
      rw [e] at hodd_t
      omega
    · exact h1
  refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hmodd i hi
    simp only [z]
    split_ifs <;> omega
  · have h1 : ((∑ i ∈ range (k + 2), z i : ℤ) : ℚ) = 0 := by
      push_cast
      rw [Finset.sum_congr rfl hz, ← Finset.mul_sum]
      have h2 : (∑ i ∈ range (k + 2), (w i : ℚ)) = 0 := by exact_mod_cast hw0
      rw [h2, mul_zero]
    exact_mod_cast h1
  · have hs := sum_tt k x A horth
    rw [Finset.sum_congr rfl fun i hi => (hm i hi).2, ← Finset.mul_sum] at hs
    rw [Finset.sum_congr rfl fun i _ => hzz i]
    apply mul_left_cancel₀ (ne_of_gt hdpos)
    rw [hs, hAdh]
    ring
  · intro l hl
    have h1 : ((∑ i ∈ range (k + 2), z i * x i l : ℤ) : ℚ) = 0 := by
      push_cast
      have e : ∀ i ∈ range (k + 2), ((z i : ℤ) : ℚ) * (x i l : ℚ) = c * ((w i : ℚ) * (x i l : ℚ)) :=
        fun i hi => by rw [hz i hi]; ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      have h2 : (∑ i ∈ range (k + 2), (w i : ℚ) * (x i l : ℚ)) = 0 := by exact_mod_cast hwx l hl
      rw [h2, mul_zero]
    exact_mod_cast h1
  · intro i hi j hj
    have hg := gram_identity k x (((k : ℤ) + 2) * A) w horth hsum hw0 hwx
      (mul_ne_zero (ne_of_gt hk2) hA) hW i j (mem_range.mp hi) (mem_range.mp hj)
    have hB : B k x i j = ∑ l ∈ range k, x i l * x j l := rfl
    rw [← hB] at hg
    have hzi := hz i hi
    have hzj := hz j hj
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte] at hg ⊢
      have hgq : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((B k x j j : ℤ) : ℚ)
          + (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * ((wN k w : ℤ) : ℚ)
          + (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((w j : ℚ) * (w j : ℚ))
          = (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((wN k w : ℤ) : ℚ) := by
        exact_mod_cast hg
      have key : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((B k x j j : ℤ) : ℚ)
          = ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ)
            * ((((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) - (A : ℚ) - (d : ℚ) * (((z j : ℤ) : ℚ) * ((z j : ℤ) : ℚ))) := by
        rw [hzj]
        linear_combination hgq + ((((k : ℤ) + 2 : ℤ) : ℚ) * (w j : ℚ) * (w j : ℚ)) * hc2
      have key2 := mul_left_cancel₀ (mul_ne_zero hWq hk2q) key
      exact_mod_cast key2
    · simp only [hij, ↓reduceIte] at hg ⊢
      have hgq : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((B k x i j : ℤ) : ℚ)
          + (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * ((wN k w : ℤ) : ℚ)
          + (((k : ℤ) + 2 : ℤ) : ℚ) * (A : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((w i : ℚ) * (w j : ℚ))
          = 0 := by
        exact_mod_cast hg
      have key : ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ) * ((B k x i j : ℤ) : ℚ)
          = ((wN k w : ℤ) : ℚ) * (((k : ℤ) + 2 : ℤ) : ℚ)
            * (0 - (A : ℚ) - (d : ℚ) * (((z i : ℤ) : ℚ) * ((z j : ℤ) : ℚ))) := by
        rw [hzi, hzj]
        linear_combination hgq + ((((k : ℤ) + 2 : ℤ) : ℚ) * (w i : ℚ) * (w j : ℚ)) * hc2
      have key2 := mul_left_cancel₀ (mul_ne_zero hWq hk2q) key
      exact_mod_cast key2

end general

/-! ## Orthogonal Latin hypercubes with `n − 2` columns -/

/-- **Proposition 4, the distances.**  Let `n ≥ 4` be even and `n² − 1 = 3 d h²` with `d` squarefree.
For every orthogonal Latin hypercube with `n` runs and `n − 2` columns there are odd integers `z_i`
with `Σ z_i = 0` and `Σ z_i² = n h²`, orthogonal to the columns, such that two different runs `i` and
`j` are at squared distance `2S − d (z_i − z_j)²`. -/
theorem general_structure_olh {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (d h : ℕ) (hd : Squarefree d) (hA : n * n - 1 = 3 * (d * h ^ 2))
    (hOLH : OLH.IsOLH n (n - 2) rows) :
    ∃ z : ℕ → ℤ, (∀ i, i < n → z i % 2 = 1) ∧ ∑ i ∈ range n, z i = 0 ∧
      ∑ i ∈ range n, z i * z i = (n : ℤ) * (h : ℤ) ^ 2 ∧
      (∀ l, l < n - 2 → ∑ i ∈ range n, z i * ent rows i l = 0) ∧
      ∀ i j, i < n → j < n → i ≠ j →
        3 * OLH.sqdist (rows.getD i []) (rows.getD j [])
          = 2 * n * ((n : ℤ) ^ 2 - 1) - 3 * d * (z i - z j) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hOLH ⊢
  have hk : k % 2 = 0 := by omega
  have h16 : 16 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul hn hn
  have hdh : 0 < d * h ^ 2 := by omega
  have hdpos : 0 < d := Nat.pos_of_mul_pos_right hdh
  have hhpos : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hdh; simp at hdh
    · exact h0
  have haZ : 3 * ((d : ℤ) * (h : ℤ) ^ 2) = ((k : ℤ) + 2) ^ 2 - 1 := by
    have e1 : ((3 * (d * h ^ 2) : ℕ) : ℤ) = (((k + 2) * (k + 2) - 1 : ℕ) : ℤ) := by rw [hA]
    rw [Nat.cast_sub (by omega)] at e1
    push_cast at e1
    linarith
  have h3c := three_colN (k + 2)
  push_cast at h3c
  have hcolN : colN (k + 2) = ((k : ℤ) + 2) * ((d : ℤ) * (h : ℤ) ^ 2) := by
    have e1 : ((k : ℤ) + 2) * (3 * ((d : ℤ) * (h : ℤ) ^ 2))
        = ((k : ℤ) + 2) * (((k : ℤ) + 2) ^ 2 - 1) := by rw [haZ]
    linarith
  have horth' : ∀ l ∈ range k, ∀ l' ∈ range k,
      ∑ i ∈ range (k + 2), ent rows i l * ent rows i l'
        = if l = l' then ((k : ℤ) + 2) * ((d : ℤ) * (h : ℤ) ^ 2) else 0 := by
    intro l hl l' hl'
    rw [olh_orth hOLH l hl l' hl', hcolN]
  have hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, ent rows i l % 2 = 1 := by
    intro i hi l hl
    have he := (ent_eq hOLH (j := l) (u := i) (mem_range.mp hl) (mem_range.mp hi)).1
    rw [he]
    push_cast
    omega
  have hApos : (0 : ℤ) < (d : ℤ) * (h : ℤ) ^ 2 := by exact_mod_cast hdh
  have hAodd : ((d : ℤ) * (h : ℤ) ^ 2) % 2 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, k + 2 = 2 * m := ⟨(k + 2) / 2, by omega⟩
    have e1 : (k + 2) * (k + 2) = 4 * (m * m) := by rw [hm]; ring
    rw [e1] at hA h16
    have e2 : (d * h ^ 2) % 2 = 1 := by
      generalize m * m = q at hA h16
      generalize d * h ^ 2 = a at hA
      omega
    have e3 : (((d * h ^ 2 : ℕ)) : ℤ) % 2 = 1 := by exact_mod_cast e2
    push_cast at e3
    exact e3
  obtain ⟨z, hzodd, hz0, hzz, hzx, hB⟩ := structure_of_array k (ent rows) ((d : ℤ) * (h : ℤ) ^ 2)
    horth' (olh_sum hOLH) hk hApos hAodd (d : ℤ) (h : ℤ) (Int.squarefree_natCast.mpr hd)
    (by exact_mod_cast hdpos) (by exact_mod_cast hhpos) rfl hodd
  refine ⟨z, fun i hi => hzodd i (mem_range.mpr hi), hz0, ?_, fun l hl => hzx l (mem_range.mpr hl), ?_⟩
  · rw [hzz]
    push_cast
    ring
  · intro i j hi hj hij
    rw [olh_sqdist hOLH i j hi hj, E_eq]
    have hii := hB i (mem_range.mpr hi) i (mem_range.mpr hi)
    have hjj := hB j (mem_range.mpr hj) j (mem_range.mpr hj)
    have hij' := hB i (mem_range.mpr hi) j (mem_range.mpr hj)
    simp only [↓reduceIte] at hii hjj
    simp only [hij, ↓reduceIte] at hij'
    rw [hii, hjj, hij']
    push_cast
    linear_combination (2 * ((k : ℤ) + 2) - 0) * haZ

/-- **Proposition 4, the two cases.**  Under the hypotheses of `general_structure_olh`, either no two
runs are closer than the bound of Theorem 5, or two runs are at squared distance at most
`2S − d (2h + 2)²`. -/
theorem gap_olh {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (d h : ℕ) (hd : Squarefree d) (hA : n * n - 1 = 3 * (d * h ^ 2))
    (hOLH : OLH.IsOLH n (n - 2) rows) :
    (∀ i j, i < n → j < n → i ≠ j →
      2 * ((n - 2 : ℕ) : ℤ) * ((n : ℤ) ^ 2 - 1)
        ≤ 3 * OLH.sqdist (rows.getD i []) (rows.getD j [])) ∨
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * OLH.sqdist (rows.getD i []) (rows.getD j [])
        ≤ 2 * n * ((n : ℤ) ^ 2 - 1) - 3 * d * (2 * (h : ℤ) + 2) ^ 2 := by
  obtain ⟨z, hzodd, _, _, _, hdist⟩ := general_structure_olh hn h2 d h hd hA hOLH
  have hne : (range n).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (range n) z hne
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (range n) z hne
  have haZ : 3 * ((d : ℤ) * (h : ℤ) ^ 2) = (n : ℤ) ^ 2 - 1 := by
    have h16 : 16 ≤ n * n := Nat.mul_le_mul hn hn
    have e1 : ((3 * (d * h ^ 2) : ℕ) : ℤ) = ((n * n - 1 : ℕ) : ℤ) := by rw [hA]
    rw [Nat.cast_sub (by omega)] at e1
    push_cast at e1
    linarith
  have hd0 : (0 : ℤ) ≤ d := by positivity
  by_cases hr : z a - z b ≤ 2 * (h : ℤ)
  · left
    intro i j hi hj hij
    rw [hdist i j hi hj hij]
    have h1 : z i - z j ≤ 2 * (h : ℤ) := by
      have := hamax i (mem_range.mpr hi)
      have := hbmin j (mem_range.mpr hj)
      linarith
    have h2' : -(2 * (h : ℤ)) ≤ z i - z j := by
      have := hamax j (mem_range.mpr hj)
      have := hbmin i (mem_range.mpr hi)
      linarith
    have hsq : (z i - z j) ^ 2 ≤ (2 * (h : ℤ)) ^ 2 := by nlinarith
    have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega)]; rfl
    rw [hcast]
    nlinarith
  · right
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have hab : a ≠ b := by
      rintro rfl
      have : (0 : ℤ) ≤ 2 * (h : ℤ) := by positivity
      linarith
    refine ⟨a, b, ha', hb', hab, ?_⟩
    rw [hdist a b ha' hb' hab]
    have hoa := hzodd a ha'
    have hob := hzodd b hb'
    have hge : 2 * (h : ℤ) + 2 ≤ z a - z b := by omega
    have hsq : (2 * (h : ℤ) + 2) ^ 2 ≤ (z a - z b) ^ 2 := by
      have : (0 : ℤ) ≤ 2 * (h : ℤ) + 2 := by positivity
      nlinarith
    nlinarith

/-- **28 runs.**  Here `(n² − 1)/3 = 261 = 29 · 3²`.  Every orthogonal Latin hypercube with 28 runs and
26 columns either attains the bound of Theorem 5, which is `13572`, or has two runs at squared
distance at most `12760`. -/
theorem gap_28 {rows : List (List ℤ)} (hOLH : OLH.IsOLH 28 26 rows) :
    (∀ i j, i < 28 → j < 28 → i ≠ j →
      13572 ≤ OLH.sqdist (rows.getD i []) (rows.getD j [])) ∨
    ∃ i j, i < 28 ∧ j < 28 ∧ i ≠ j ∧ OLH.sqdist (rows.getD i []) (rows.getD j []) ≤ 12760 := by
  have h29 : Squarefree 29 := squarefree_of_forall_lt 29 6 (by norm_num) (by norm_num) (by decide)
  rcases gap_olh (n := 28) (by norm_num) (by norm_num) 29 3 h29 (by norm_num) hOLH with h | h
  · left
    intro i j hi hj hij
    have := h i j hi hj hij
    generalize OLH.sqdist (rows.getD i []) (rows.getD j []) = s at this ⊢
    norm_num at this
    omega
  · right
    obtain ⟨i, j, hi, hj, hij, hle⟩ := h
    refine ⟨i, j, hi, hj, hij, ?_⟩
    generalize OLH.sqdist (rows.getD i []) (rows.getD j []) = s at hle ⊢
    norm_num at hle
    omega

end OLHDist
