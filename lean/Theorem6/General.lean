import Theorem6.TwoClasses

/-!
# Designs with `n − 2` columns when `(n² − 1)/3` is not squarefree

The proof of Theorem 6 gives a statement for every even `n` that is not divisible by 3.  Write
`(n² − 1)/3 = a b²` with `a` squarefree.  Then the vectors that are orthogonal to the columns of an
OLH(n, n − 2) and to the all-ones vector are the multiples of an integer vector `s` with odd entries
and squared length `n b²`, and the run `i` has squared length `(n − 1)(n² − 1)/3 − a s_i²`
(`odd_vector_olh`).  For `b = 1` all `s_i` are `±1`: this is Theorem 6.

For 28 runs, `(n² − 1)/3 = 261 = 29 · 3²`, so the `s_i` are odd integers with squares summing to 252
(`odd_vector_28`).  Hence every run has squared length 6786 and the runs split into two classes, or some
run has squared length 7018 (`two_classes_or_long_run_28`).
-/

open Finset

namespace OLHDist

/-- If `a b² t` is a perfect square and `a` is squarefree, then `t = a c²`. -/
theorem eq_mul_sq_of_isSquare {a b t : ℤ} (ha : Squarefree a) (hb : b ≠ 0)
    (h : IsSquare (a * b ^ 2 * t)) : ∃ c : ℤ, t = a * c ^ 2 := by
  obtain ⟨r, hr⟩ := h
  have h1 : IsSquare (a * t) := isSquare_of_sq_mul hb (c := r) (by rw [pow_two r, ← hr]; ring)
  obtain ⟨u, hu⟩ := ha.dvd_of_isSquare_mul h1
  obtain ⟨q, hq⟩ := h1
  have ha0 : a ≠ 0 := ha.ne_zero
  obtain ⟨c, hc⟩ : IsSquare u := isSquare_of_sq_mul ha0 (c := q) (by rw [pow_two q, ← hq, hu]; ring)
  exact ⟨c, by rw [hu, hc]; ring⟩

section general

variable (k : ℕ) (x : ℕ → ℕ → ℤ) (A : ℤ)
variable (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
    ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then ((k : ℤ) + 2) * A else 0)
variable (hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0)

include horth hsum in
/-- **The missing direction, for an integer array.**  Let `x` have `n = k + 2` rows and `k` columns,
with `k` even, all entries odd, the columns mutually orthogonal with squared length `n A` and sum
zero, and let `A = a b²` be odd with `a` squarefree.  Then there is an integer vector `s` with odd
entries and squared length `n b²` that sums to zero and is orthogonal to every column, and row `i` has
squared length `(n − 1) A − a s_i²`. -/
theorem odd_vector (hk : k % 2 = 0) (a b : ℤ) (hAab : A = a * b ^ 2) (ha : Squarefree a)
    (hapos : 0 < a) (hbpos : 0 < b) (hAodd : A % 2 = 1)
    (hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, x i l % 2 = 1) :
    ∃ s : ℕ → ℤ, (∀ i ∈ range (k + 2), s i % 2 = 1) ∧ ∑ i ∈ range (k + 2), s i = 0 ∧
      (∀ l ∈ range k, ∑ i ∈ range (k + 2), s i * x i l = 0) ∧
      ∑ i ∈ range (k + 2), s i * s i = ((k : ℤ) + 2) * b ^ 2 ∧
      ∀ i ∈ range (k + 2), ∑ l ∈ range k, x i l * x i l = ((k : ℤ) + 1) * A - a * (s i * s i) := by
  obtain ⟨w, ⟨j, hj, hwj⟩, hw0, hwx⟩ := exists_kernel k x
  have hWpos : 0 < wN k w := by
    unfold wN
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (w i)) ⟨j, hj, mul_self_pos.mpr hwj⟩
  have hW : wN k w ≠ 0 := ne_of_gt hWpos
  have ha0 : a ≠ 0 := ne_of_gt hapos
  have hb0 : b ≠ 0 := ne_of_gt hbpos
  have hA : A ≠ 0 := by rw [hAab]; exact mul_ne_zero ha0 (pow_ne_zero 2 hb0)
  have hk2 : ((k : ℤ) + 2) ≠ 0 := by positivity
  -- t_i = a c_i²
  have hex : ∀ i, ∃ c : ℤ, i ∈ range (k + 2) → tt k x A i = a * c ^ 2 := by
    intro i
    by_cases hi : i ∈ range (k + 2)
    · have hsq := isSquare_A_tt k x A w horth hsum hw0 hwx hk hA hW i (mem_range.mp hi)
      rw [hAab] at hsq
      obtain ⟨c, hc⟩ := eq_mul_sq_of_isSquare ha hb0 hsq
      exact ⟨c, fun _ => by rw [← hAab] at hc; exact hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using hex
  have hcodd : ∀ i ∈ range (k + 2), c i % 2 = 1 := by
    intro i hi
    have h1 := tt_odd k x A hk hAodd i (hodd i hi)
    rw [hc i hi] at h1
    rcases Int.emod_two_eq_zero_or_one (c i) with h | h
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m : ℤ, c i = 2 * m := ⟨c i / 2, by omega⟩
      have e : a * c i ^ 2 = 2 * (2 * a * m ^ 2) := by rw [hm]; ring
      rw [e] at h1
      omega
    · exact h
  -- W c_i² = n b² w_i²
  have hWc : ∀ i ∈ range (k + 2), wN k w * c i ^ 2 = ((k : ℤ) + 2) * b ^ 2 * (w i * w i) := by
    intro i hi
    have h := wN_mul_tt k x A w horth hsum hw0 hwx hA hW i (mem_range.mp hi)
    rw [hc i hi, hAab] at h
    apply mul_left_cancel₀ ha0
    linear_combination h
  have h0 : (0 : ℕ) ∈ range (k + 2) := mem_range.mpr (by omega)
  have hc0 : c 0 ≠ 0 := by
    intro h
    have := hcodd 0 h0
    rw [h] at this
    omega
  have hw00 : w 0 ≠ 0 := by
    intro h
    have h1 := hWc 0 h0
    rw [h] at h1
    simp at h1
    rcases h1 with h1 | h1
    · exact hW h1
    · exact hc0 h1
  have hnb : ((k : ℤ) + 2) * b ^ 2 ≠ 0 := mul_ne_zero hk2 (pow_ne_zero 2 hb0)
  have hcross : ∀ i ∈ range (k + 2), w i * c 0 = w 0 * c i ∨ w i * c 0 = -(w 0 * c i) := by
    intro i hi
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    apply mul_left_cancel₀ hnb
    apply mul_left_cancel₀ hW
    linear_combination (c i ^ 2 * wN k w) * hWc 0 h0 - (c 0 ^ 2 * wN k w) * hWc i hi
  -- the signs
  let s : ℕ → ℤ := fun i => if w i * c 0 = w 0 * c i then c i else -c i
  have hs : ∀ i ∈ range (k + 2), w i * c 0 = w 0 * s i := by
    intro i hi
    by_cases h : w i * c 0 = w 0 * c i
    · simp only [s, h, ite_true]
    · rcases hcross i hi with h' | h'
      · exact absurd h' h
      · simp only [s, h, ite_false]
        rw [h']; ring
  have hsq : ∀ i, s i * s i = c i ^ 2 := by
    intro i
    by_cases h : w i * c 0 = w 0 * c i
    · simp only [s, h, ite_true]; ring
    · simp only [s, h, ite_false]; ring
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hcodd i hi
    by_cases h : w i * c 0 = w 0 * c i
    · simp only [s, h, ite_true]; exact this
    · simp only [s, h, ite_false]; omega
  · apply mul_left_cancel₀ hw00
    rw [Finset.mul_sum, mul_zero]
    have : ∑ i ∈ range (k + 2), w 0 * s i = ∑ i ∈ range (k + 2), w i * c 0 :=
      Finset.sum_congr rfl fun i hi => (hs i hi).symm
    rw [this, ← Finset.sum_mul, hw0, zero_mul]
  · intro l hl
    apply mul_left_cancel₀ hw00
    rw [Finset.mul_sum, mul_zero]
    have : ∑ i ∈ range (k + 2), w 0 * (s i * x i l) = ∑ i ∈ range (k + 2), c 0 * (w i * x i l) :=
      Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, ← hs i hi]; ring
    rw [this, ← Finset.mul_sum, hwx l hl, mul_zero]
  · apply mul_left_cancel₀ ha0
    have h1 := sum_tt k x A horth
    have h2 : ∑ i ∈ range (k + 2), tt k x A i = ∑ i ∈ range (k + 2), a * (s i * s i) :=
      Finset.sum_congr rfl fun i hi => by rw [hc i hi, hsq i]
    rw [h2, ← Finset.mul_sum, hAab] at h1
    linear_combination h1
  · intro i hi
    have h1 := hc i hi
    unfold tt at h1
    rw [hsq i]
    linarith

end general

/-! ## Orthogonal Latin hypercubes -/

/-- **The missing direction.**  Let `n ≥ 4` be even and not divisible by 3, and let
`(n² − 1)/3 = a b²` with `a` squarefree.  For every orthogonal Latin hypercube with `n` runs and
`n − 2` columns there is an integer vector `s` with odd entries and squared length `n b²` that sums to
zero and is orthogonal to every column, and the run `i` has squared length
`(n − 1)(n² − 1)/3 − a s_i²`. -/
theorem odd_vector_olh {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (a b : ℕ) (hab : (n * n - 1) / 3 = a * b ^ 2) (ha : Squarefree a)
    (h : OLH.IsOLH n (n - 2) rows) :
    ∃ s : ℕ → ℤ, (∀ i, i < n → s i % 2 = 1) ∧ ∑ i ∈ range n, s i = 0 ∧
      (∀ l, l < n - 2 → ∑ i ∈ range n, s i * ent rows i l = 0) ∧
      ∑ i ∈ range n, s i * s i = (n : ℤ) * (b : ℤ) ^ 2 ∧
      ∀ i, i < n →
        3 * ∑ l ∈ range (n - 2), ent rows i l * ent rows i l
          = ((n : ℤ) - 1) * ((n : ℤ) ^ 2 - 1) - 3 * (a : ℤ) * (s i * s i) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at h ⊢
  have hk : k % 2 = 0 := by omega
  have h16 : 16 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul hn hn
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (k + 2) * (k + 2) - 1 = 3 * A := by
    have hm := Nat.mul_mod (k + 2) (k + 2) 3
    have h3' : (k + 2) % 3 = 1 ∨ (k + 2) % 3 = 2 := by omega
    have h1 : ((k + 2) * (k + 2)) % 3 = 1 := by
      rcases h3' with e | e <;> rw [e] at hm <;> omega
    exact ⟨((k + 2) * (k + 2) - 1) / 3, by omega⟩
  have hdiv : ((k + 2) * (k + 2) - 1) / 3 = A := by omega
  rw [hdiv] at hab
  have hAZ : 3 * (A : ℤ) = ((k : ℤ) + 2) ^ 2 - 1 := by
    have e1 : ((3 * A : ℕ) : ℤ) = (((k + 2) * (k + 2) - 1 : ℕ) : ℤ) := by rw [hA]
    rw [Nat.cast_sub (by omega)] at e1
    push_cast at e1
    linarith
  have h3c := three_colN (k + 2)
  push_cast at h3c
  have hcolN : colN (k + 2) = ((k : ℤ) + 2) * A := by
    have e1 : ((k : ℤ) + 2) * (3 * A) = ((k : ℤ) + 2) * (((k : ℤ) + 2) ^ 2 - 1) := by rw [hAZ]
    linarith
  have horth' : ∀ l ∈ range k, ∀ l' ∈ range k,
      ∑ i ∈ range (k + 2), ent rows i l * ent rows i l'
        = if l = l' then ((k : ℤ) + 2) * A else 0 := by
    intro l hl l' hl'
    rw [olh_orth h l hl l' hl', hcolN]
  have hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, ent rows i l % 2 = 1 := by
    intro i hi l hl
    have he := (ent_eq h (j := l) (u := i) (mem_range.mp hl) (mem_range.mp hi)).1
    rw [he]
    push_cast
    omega
  have hApos : 0 < A := by omega
  have hAodd : (A : ℤ) % 2 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, k + 2 = 2 * m := ⟨(k + 2) / 2, by omega⟩
    have e1 : (k + 2) * (k + 2) = 4 * (m * m) := by rw [hm]; ring
    rw [e1] at hA
    generalize m * m = q at hA
    omega
  have hapos : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · rw [hb] at hab; simp at hab; omega
    · exact hb
  have hAab : (A : ℤ) = (a : ℤ) * (b : ℤ) ^ 2 := by exact_mod_cast hab
  obtain ⟨s, hs1, hs2, hs3, hs4, hs5⟩ := odd_vector k (ent rows) (A : ℤ) horth' (olh_sum h) hk
    (a : ℤ) (b : ℤ) hAab (Int.squarefree_natCast.mpr ha) (by exact_mod_cast hapos)
    (by exact_mod_cast hbpos) hAodd hodd
  refine ⟨s, fun i hi => hs1 i (mem_range.mpr hi), hs2, fun l hl => hs3 l (mem_range.mpr hl), ?_, ?_⟩
  · rw [hs4]; push_cast; ring
  · intro i hi
    rw [hs5 i (mem_range.mpr hi)]
    push_cast
    linear_combination ((k : ℤ) + 1) * hAZ

/-- **28 runs.**  For every orthogonal Latin hypercube with 28 runs and 26 columns there is an integer
vector `s` with odd entries whose squares sum to 252, that sums to zero and is orthogonal to every
column, and the run `i` has squared length `7047 − 29 s_i²`. -/
theorem odd_vector_28 {rows : List (List ℤ)} (h : OLH.IsOLH 28 26 rows) :
    ∃ s : ℕ → ℤ, (∀ i, i < 28 → s i % 2 = 1) ∧ ∑ i ∈ range 28, s i = 0 ∧
      (∀ l, l < 26 → ∑ i ∈ range 28, s i * ent rows i l = 0) ∧
      ∑ i ∈ range 28, s i * s i = 252 ∧
      ∀ i, i < 28 → ∑ l ∈ range 26, ent rows i l * ent rows i l = 7047 - 29 * (s i * s i) := by
  have hsf : Squarefree 29 := squarefree_of_forall_lt 29 6 (by norm_num) (by norm_num) (by decide)
  obtain ⟨s, h1, h2, h3, h4, h5⟩ :=
    odd_vector_olh (n := 28) (by norm_num) (by norm_num) (by norm_num) 29 3 (by norm_num) hsf h
  refine ⟨s, h1, h2, h3, ?_, fun i hi => ?_⟩
  · rw [h4]; norm_num
  · have := h5 i hi
    norm_num at this
    omega

/-- **28 runs, the two cases.**  In an orthogonal Latin hypercube with 28 runs and 26 columns, either
every run has squared length 6786 and the runs split into two classes of 14 on which every column sums
to zero, or some run has squared length 7018. -/
theorem two_classes_or_long_run_28 {rows : List (List ℤ)} (h : OLH.IsOLH 28 26 rows) :
    (∃ e : ℕ → ℤ, (∀ i, i < 28 → e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range 28, e i = 0 ∧
        (∀ l, l < 26 → ∑ i ∈ range 28, e i * ent rows i l = 0) ∧
        ∀ i, i < 28 → ∑ l ∈ range 26, ent rows i l * ent rows i l = 6786) ∨
      ∃ i, i < 28 ∧ ∑ l ∈ range 26, ent rows i l * ent rows i l = 7018 := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := odd_vector_28 h
  by_cases hone : ∃ i, i < 28 ∧ s i * s i = 1
  · obtain ⟨i, hi, hsi⟩ := hone
    exact Or.inr ⟨i, hi, by rw [h5 i hi, hsi]; norm_num⟩
  · left
    have hge : ∀ i ∈ range 28, 0 ≤ s i * s i - 9 := by
      intro i hi
      have ho := h1 i (mem_range.mp hi)
      have hne : s i * s i ≠ 1 := fun hh => hone ⟨i, mem_range.mp hi, hh⟩
      obtain ⟨m, hm⟩ : ∃ m : ℤ, s i = 2 * m + 1 := ⟨s i / 2, by omega⟩
      rw [hm] at hne ⊢
      have hm' : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ 1 ≤ m := by omega
      rcases hm' with hm' | hm' | hm' | hm'
      · nlinarith
      · rw [hm'] at hne; norm_num at hne
      · rw [hm'] at hne; norm_num at hne
      · nlinarith
    have hsum0 : ∑ i ∈ range 28, (s i * s i - 9) = 0 := by
      rw [Finset.sum_sub_distrib, h4, Finset.sum_const, card_range]
      norm_num
    have hnine : ∀ i, i < 28 → s i * s i = 9 := by
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum0 i (mem_range.mpr hi)
      linarith
    have hpm : ∀ i, i < 28 → s i = 3 ∨ s i = -3 := by
      intro i hi
      have h9 := hnine i hi
      have h9' : (s i - 3) * (s i + 3) = 0 := by linarith
      rcases mul_eq_zero.mp h9' with hh | hh
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine ⟨fun i => if s i = 3 then 1 else -1, ?_, ?_, ?_, ?_⟩
    · intro i _
      by_cases hh : s i = 3 <;> simp [hh]
    · have e : ∑ i ∈ range 28, s i = ∑ i ∈ range 28, 3 * (if s i = 3 then (1 : ℤ) else -1) :=
        Finset.sum_congr rfl fun i hi => by
          rcases hpm i (mem_range.mp hi) with hh | hh <;> simp [hh]
      rw [h2, ← Finset.mul_sum] at e
      linarith
    · intro l hl
      have e : ∑ i ∈ range 28, s i * ent rows i l
          = ∑ i ∈ range 28, 3 * ((if s i = 3 then (1 : ℤ) else -1) * ent rows i l) :=
        Finset.sum_congr rfl fun i hi => by
          rcases hpm i (mem_range.mp hi) with hh | hh <;> simp [hh]
      rw [h3 l hl, ← Finset.mul_sum] at e
      linarith
    · intro i hi
      rw [h5 i hi, hnine i hi]
      norm_num

end OLHDist
