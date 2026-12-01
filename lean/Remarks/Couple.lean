import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Theorem4.Paley

/-!
# Coupling an orthogonal array with an orthogonal Latin hypercube

The construction of Lin, Mukerjee and Tang (2009).  Let `L` be an orthogonal Latin hypercube with
`s` runs and `p` columns, and let `B` be an orthogonal array of strength two with `s²` rows, `k`
columns and the symbols `0, …, s - 1`.  For every column `q` of `L` and every pair `(c, c + 1)` of
columns of `B` with `c` even, take the two columns

    s a + b   and   -a + s b,     a_i = L (B i c) q,   b_i = L (B i (c + 1)) q.

* `couple_isOLH`: these `p · 2⌊k/2⌋` columns form an orthogonal Latin hypercube with `s²` runs.
* `exists_couple_primePow`: for a prime power `q`, an orthogonal Latin hypercube with `q` runs and
  `p` columns gives one with `q²` runs and `p · 2⌊(q + 1)/2⌋` columns (the array is `oaF` of
  `Theorem4/Paley.lean`, over the field with `q` elements).

For `p = 1` and `L` the column of the levels this is `OLH.oa_isOLH` (Lemma 4 of the paper).
-/

namespace OLHCouple

open OLH OLHTour

/-- The entry of run `a` and column `q` of the design `L`. -/
def bent (L : List (List ℤ)) (a q : ℕ) : ℤ := (L.getD a []).getD q 0

/-- Column `j = q w + r` of the coupled design, `w = 2⌊k/2⌋`: the column `r` of `OLH.oaEntry`
with the symbols replaced by the entries of column `q` of `L`. -/
def cplEntry (s w : ℕ) (B : ℕ → ℕ → ℕ) (L : List (List ℤ)) (i j : ℕ) : ℤ :=
  oaA s (j % w) * bent L (B i (j % w - j % w % 2)) (j / w)
    + oaB s (j % w) * bent L (B i (j % w - j % w % 2 + 1)) (j / w)

theorem sumTo_const (c : ℤ) : ∀ n : ℕ, sumTo n (fun _ => c) = (n : ℤ) * c
  | 0 => by simp [sumTo]
  | n + 1 => by
      show sumTo n (fun _ => c) + c = ((n + 1 : ℕ) : ℤ) * c
      rw [sumTo_const c n]
      push_cast
      ring

/-! ## The base design -/

section base

variable {s p : ℕ} {L : List (List ℤ)}

theorem col_base (hL : IsOLH s p L) (q : ℕ) :
    col L q = (List.range s).map (fun a => bent L a q) := by
  obtain ⟨hlen, _, _, _⟩ := hL
  unfold col
  rw [map_eq_map_range (fun r : List ℤ => r.getD q 0) [] L, hlen]
  rfl

theorem base_level (hL : IsOLH s p L) {q : ℕ} (hq : q < p) {a : ℕ} (ha : a < s) :
    ∃ x : ℕ, x < s ∧ bent L a q = 2 * (x : ℤ) - ((s : ℤ) - 1) := by
  have hperm := hL.2.2.1 q hq
  rw [col_base hL q] at hperm
  have hmem : bent L a q ∈ levels s :=
    hperm.subset (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)
  rw [levels_eq] at hmem
  obtain ⟨x, hx, e⟩ := List.mem_map.mp hmem
  exact ⟨x, List.mem_range.mp hx, e.symm⟩

theorem base_inj (hL : IsOLH s p L) {q : ℕ} (hq : q < p) {a a' : ℕ} (ha : a < s) (ha' : a' < s)
    (h : bent L a q = bent L a' q) : a = a' := by
  have hperm := hL.2.2.1 q hq
  rw [col_base hL q] at hperm
  have hnd : (levels s).Nodup := by
    rw [levels_eq]
    refine List.Nodup.map ?_ List.nodup_range
    intro x y hxy
    have h' : 2 * (x : ℤ) - ((s : ℤ) - 1) = 2 * (y : ℤ) - ((s : ℤ) - 1) := hxy
    omega
  have hnd' := hperm.nodup_iff.mpr hnd
  exact List.inj_on_of_nodup_map hnd' (List.mem_range.mpr ha) (List.mem_range.mpr ha') h

theorem base_sum (hL : IsOLH s p L) {q : ℕ} (hq : q < p) :
    sumTo s (fun a => bent L a q) = 0 := by
  have hperm := hL.2.2.1 q hq
  rw [col_base hL q] at hperm
  rw [← rsum_map_range, rsum_perm hperm, levels_eq, rsum_map_range]
  exact sumTo_beta s

theorem base_orth (hL : IsOLH s p L) {q₁ q₂ : ℕ} (h₁ : q₁ < p) (h₂ : q₂ < p) (hne : q₁ ≠ q₂) :
    sumTo s (fun a => bent L a q₁ * bent L a q₂) = 0 := by
  have h := hL.2.2.2 q₁ h₁ q₂ h₂ hne
  rw [col_base hL q₁, col_base hL q₂, dot_map_range] at h
  exact h

end base

/-! ## Sums over the rows of the array -/

section arr

variable {s k : ℕ} {B : ℕ → ℕ → ℕ}

/-- Two different columns of the array: if `g` sums to zero over the symbols, the sum of
`f (B i c₁) g (B i c₂)` over the rows is zero. -/
theorem oa_prod (hB : IsOA s k B) {c₁ c₂ : ℕ} (h₁ : c₁ < k) (h₂ : c₂ < k) (hne : c₁ ≠ c₂)
    (f g : ℕ → ℤ) (hg : sumTo s g = 0) :
    sumTo (s * s) (fun i => f (B i c₁) * g (B i c₂)) = 0 := by
  rw [oa_sum hB h₁ h₂ hne (fun a b => f a * g b)]
  rw [sumTo_congr (g := fun _ => 0) (fun a _ => by rw [sumTo_const_mul, hg]; simp)]
  exact sumTo_zero s

/-- One column of the array: every symbol occurs `s` times. -/
theorem oa_one (hB : IsOA s k B) {c c' : ℕ} (h : c < k) (h' : c' < k) (hne : c ≠ c')
    (f : ℕ → ℤ) : sumTo (s * s) (fun i => f (B i c)) = (s : ℤ) * sumTo s f := by
  rw [oa_sum hB h h' hne (fun a _ => f a)]
  rw [sumTo_congr (g := fun a => (s : ℤ) * f a) (fun a _ => sumTo_const (f a) s)]
  exact sumTo_const_mul s (s : ℤ) f

/-- The rows of the array are determined by two of their entries. -/
theorem oa_row_inj (hB : IsOA s k B) {c c' : ℕ} (h : c < k) (h' : c' < k) (hne : c ≠ c')
    {i i' : ℕ} (hi : i < s * s) (hi' : i' < s * s) (e : B i c = B i' c)
    (e' : B i c' = B i' c') : i = i' := by
  have hp := hB.2 c h c' h' hne
  have hnd := hp.nodup_iff.mpr List.nodup_range
  refine List.inj_on_of_nodup_map hnd (List.mem_range.mpr hi) (List.mem_range.mpr hi') ?_
  show B i c * s + B i c' = B i' c * s + B i' c'
  rw [e, e']

end arr

/-! ## The coupled design -/

section couple

variable {s k p : ℕ} {B : ℕ → ℕ → ℕ} {L : List (List ℤ)}

/-- The sum over the rows of the product of two columns of the array, with the symbols replaced by
the entries of two columns of the base design. -/
theorem sum_cols (hB : IsOA s k B) (hL : IsOLH s p L) (hk : 2 ≤ k) {c c' q q' : ℕ}
    (hc : c < k) (hc' : c' < k) (hq' : q' < p) :
    sumTo (s * s) (fun i => bent L (B i c) q * bent L (B i c') q')
      = if c = c' then (s : ℤ) * sumTo s (fun a => bent L a q * bent L a q') else 0 := by
  by_cases h : c = c'
  · subst h
    simp only [↓reduceIte]
    obtain ⟨c'', hc'', hne⟩ : ∃ c'', c'' < k ∧ c ≠ c'' := by
      by_cases h0 : c = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, h0⟩
    exact oa_one hB hc hc'' hne (fun a => bent L a q * bent L a q')
  · simp only [eq_false h, ↓reduceIte]
    exact oa_prod hB hc hc' h (fun a => bent L a q) (fun a => bent L a q') (base_sum hL hq')

/-- A column of the coupled design is a rearrangement of the levels of `s²` runs. -/
theorem couple_col (hB : IsOA s k B) (hL : IsOLH s p L) {q r : ℕ} (hq : q < p)
    (hr : r < 2 * (k / 2)) :
    ((List.range (s * s)).map (fun i =>
      oaA s r * bent L (B i (r - r % 2)) q + oaB s r * bent L (B i (r - r % 2 + 1)) q)).Perm
      (levels (s * s)) := by
  have hc0 : r - r % 2 < k := by omega
  have hc1 : r - r % 2 + 1 < k := by omega
  -- the two entries of the base design in row `i`, as levels
  have dec : ∀ i, i < s * s → ∃ x y : ℕ, x < s ∧ y < s
      ∧ bent L (B i (r - r % 2)) q = 2 * (x : ℤ) - ((s : ℤ) - 1)
      ∧ bent L (B i (r - r % 2 + 1)) q = 2 * (y : ℤ) - ((s : ℤ) - 1) := by
    intro i hi
    obtain ⟨x, hx, ex⟩ := base_level hL hq (hB.1 i hi _ hc0)
    obtain ⟨y, hy, ey⟩ := base_level hL hq (hB.1 i hi _ hc1)
    exact ⟨x, y, hx, hy, ex, ey⟩
  -- every entry is `2 t - (s² - 1)` with `t < s²`, and `t` determines the two levels
  have key : ∀ i, i < s * s → ∃ t : ℕ, t < s * s
      ∧ oaA s r * bent L (B i (r - r % 2)) q + oaB s r * bent L (B i (r - r % 2 + 1)) q
          = 2 * (t : ℤ) - (((s * s : ℕ) : ℤ) - 1)
      ∧ ∀ i', i' < s * s → ∀ t' : ℕ,
          oaA s r * bent L (B i' (r - r % 2)) q + oaB s r * bent L (B i' (r - r % 2 + 1)) q
            = 2 * (t' : ℤ) - (((s * s : ℕ) : ℤ) - 1) → t = t' → i = i' := by
    intro i hi
    obtain ⟨x, y, hx, hy, ex, ey⟩ := dec i hi
    rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar
    · -- even: `s a + b`
      have hA : oaA s r = (s : ℤ) := by simp [oaA, hpar]
      have hBc : oaB s r = 1 := by simp [oaB, hpar]
      refine ⟨x * s + y, digit_lt hx hy, ?_, ?_⟩
      · rw [hA, hBc, ex, ey]
        push_cast
        ring
      · intro i' hi' t' e' ht
        obtain ⟨x', y', hx', hy', ex', ey'⟩ := dec i' hi'
        rw [hA, hBc, ex', ey'] at e'
        have e2 : (2 : ℤ) * ((x' * s + y' : ℕ) : ℤ) = 2 * (t' : ℤ) := by
          push_cast
          push_cast at e'
          linarith
        have e3 : x' * s + y' = t' := by omega
        rw [← ht] at e3
        have dx : x' = x := by
          have := congrArg (fun z => z / s) e3
          simpa [digit_div hy', digit_div hy] using this
        have dy : y' = y := by
          have := congrArg (fun z => z % s) e3
          simpa [digit_mod hy', digit_mod hy] using this
        rw [dx] at ex'
        rw [dy] at ey'
        exact oa_row_inj hB hc0 hc1 (by omega) hi hi'
          (base_inj hL hq (hB.1 i hi _ hc0) (hB.1 i' hi' _ hc0) (ex.trans ex'.symm))
          (base_inj hL hq (hB.1 i hi _ hc1) (hB.1 i' hi' _ hc1) (ey.trans ey'.symm))
    · -- odd: `-a + s b`
      have hA : oaA s r = -1 := by simp [oaA, hpar]
      have hBc : oaB s r = (s : ℤ) := by simp [oaB, hpar]
      have cast : ∀ z : ℕ, z < s → ((s - 1 - z : ℕ) : ℤ) = (s : ℤ) - 1 - (z : ℤ) := by
        intro z hz
        omega
      refine ⟨y * s + (s - 1 - x), digit_lt hy (by omega), ?_, ?_⟩
      · rw [hA, hBc, ex, ey]
        push_cast
        rw [cast x hx]
        ring
      · intro i' hi' t' e' ht
        obtain ⟨x', y', hx', hy', ex', ey'⟩ := dec i' hi'
        rw [hA, hBc, ex', ey'] at e'
        have e2 : (2 : ℤ) * ((y' * s + (s - 1 - x') : ℕ) : ℤ) = 2 * (t' : ℤ) := by
          push_cast
          rw [cast x' hx']
          push_cast at e'
          linarith
        have e3 : y' * s + (s - 1 - x') = t' := by omega
        rw [← ht] at e3
        have hlx : s - 1 - x < s := by omega
        have hlx' : s - 1 - x' < s := by omega
        have dy : y' = y := by
          have := congrArg (fun z => z / s) e3
          simpa [digit_div hlx', digit_div hlx] using this
        have dx0 : s - 1 - x' = s - 1 - x := by
          have := congrArg (fun z => z % s) e3
          simpa [digit_mod hlx', digit_mod hlx] using this
        have dx : x' = x := by omega
        rw [dx] at ex'
        rw [dy] at ey'
        exact oa_row_inj hB hc0 hc1 (by omega) hi hi'
          (base_inj hL hq (hB.1 i hi _ hc0) (hB.1 i' hi' _ hc0) (ex.trans ex'.symm))
          (base_inj hL hq (hB.1 i hi _ hc1) (hB.1 i' hi' _ hc1) (ey.trans ey'.symm))
  -- injective with values among the levels: a rearrangement of the levels
  have hnd : ((List.range (s * s)).map (fun i =>
      oaA s r * bent L (B i (r - r % 2)) q + oaB s r * bent L (B i (r - r % 2 + 1)) q)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi i' hi' e
    have hi0 := List.mem_range.mp hi
    have hi0' := List.mem_range.mp hi'
    obtain ⟨t, _, et, hinj⟩ := key i hi0
    exact hinj i' hi0' t (e ▸ et) rfl
  have hsub : (List.range (s * s)).map (fun i =>
      oaA s r * bent L (B i (r - r % 2)) q + oaB s r * bent L (B i (r - r % 2 + 1)) q)
      ⊆ levels (s * s) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    obtain ⟨t, ht, et, _⟩ := key i (List.mem_range.mp hi)
    rw [levels_eq, et]
    exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  exact (hnd.subperm hsub).perm_of_length_le (by simp [levels_eq])

/-- **The coupling of Lin, Mukerjee and Tang.**  An orthogonal array of strength two with `s²` rows,
`k` columns and `s` symbols, and an orthogonal Latin hypercube with `s` runs and `p` columns, give
an orthogonal Latin hypercube with `s²` runs and `p · 2⌊k/2⌋` columns. -/
theorem couple_isOLH (hB : IsOA s k B) (hL : IsOLH s p L) :
    IsOLH (s * s) (p * (2 * (k / 2)))
      (mkRows (s * s) (p * (2 * (k / 2))) (cplEntry s (2 * (k / 2)) B L)) := by
  have hw0 : ∀ j, j < p * (2 * (k / 2)) → 0 < 2 * (k / 2) := by
    intro j hj
    rcases Nat.eq_zero_or_pos (2 * (k / 2)) with h0 | h0
    · rw [h0, Nat.mul_zero] at hj
      omega
    · exact h0
  have hdiv : ∀ j, j < p * (2 * (k / 2)) → j / (2 * (k / 2)) < p := by
    intro j hj
    exact (Nat.div_lt_iff_lt_mul (hw0 j hj)).mpr hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mkRows]
  · intro r hr
    simp only [mkRows, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · intro j hj
    rw [col_mkRows _ _ _ _ hj]
    exact couple_col hB hL (hdiv j hj) (Nat.mod_lt _ (hw0 j hj))
  · intro j₁ hj₁ j₂ hj₂ hne
    rw [col_mkRows _ _ _ _ hj₁, col_mkRows _ _ _ _ hj₂, dot_map_range]
    simp only [cplEntry]
    rw [sumTo_bilin]
    have hpos := hw0 j₁ hj₁
    have hk : 2 ≤ k := by omega
    have hr₁ : j₁ % (2 * (k / 2)) < 2 * (k / 2) := Nat.mod_lt _ hpos
    have hr₂ : j₂ % (2 * (k / 2)) < 2 * (k / 2) := Nat.mod_lt _ hpos
    have hq₁ := hdiv j₁ hj₁
    have hq₂ := hdiv j₂ hj₂
    have hrne : j₁ / (2 * (k / 2)) = j₂ / (2 * (k / 2))
        → j₁ % (2 * (k / 2)) ≠ j₂ % (2 * (k / 2)) := by
      intro hqq hmod
      apply hne
      rw [← Nat.div_add_mod j₁ (2 * (k / 2)), ← Nat.div_add_mod j₂ (2 * (k / 2)), hqq, hmod]
    generalize j₁ % (2 * (k / 2)) = r₁ at hr₁ hrne ⊢
    generalize j₂ % (2 * (k / 2)) = r₂ at hr₂ hrne ⊢
    have hu₁ : r₁ - r₁ % 2 < k := by omega
    have hv₁ : r₁ - r₁ % 2 + 1 < k := by omega
    have hu₂ : r₂ - r₂ % 2 < k := by omega
    have hv₂ : r₂ - r₂ % 2 + 1 < k := by omega
    rw [sum_cols hB hL hk hu₁ hu₂ hq₂, sum_cols hB hL hk hu₁ hv₂ hq₂,
      sum_cols hB hL hk hv₁ hu₂ hq₂, sum_cols hB hL hk hv₁ hv₂ hq₂]
    have n1 : ¬ (r₁ - r₁ % 2 = r₂ - r₂ % 2 + 1) := by omega
    have n2 : ¬ (r₁ - r₁ % 2 + 1 = r₂ - r₂ % 2) := by omega
    simp only [eq_false n1, eq_false n2, ↓reduceIte]
    by_cases hqq : j₁ / (2 * (k / 2)) = j₂ / (2 * (k / 2))
    · -- the same column of the base design
      by_cases hcc : r₁ - r₁ % 2 = r₂ - r₂ % 2
      · have hcc' : r₁ - r₁ % 2 + 1 = r₂ - r₂ % 2 + 1 := by omega
        simp only [eq_true hcc, eq_true hcc', ↓reduceIte]
        -- the two columns of one pair
        have hrr := hrne hqq
        have hpar : (r₁ % 2 = 0 ∧ r₂ % 2 = 1) ∨ (r₁ % 2 = 1 ∧ r₂ % 2 = 0) := by omega
        rcases hpar with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · have a1 : oaA s r₁ = (s : ℤ) := by simp [oaA, p1]
          have b1 : oaB s r₁ = 1 := by simp [oaB, p1]
          have a2 : oaA s r₂ = -1 := by simp [oaA, p2]
          have b2 : oaB s r₂ = (s : ℤ) := by simp [oaB, p2]
          rw [a1, b1, a2, b2]
          ring
        · have a1 : oaA s r₁ = -1 := by simp [oaA, p1]
          have b1 : oaB s r₁ = (s : ℤ) := by simp [oaB, p1]
          have a2 : oaA s r₂ = (s : ℤ) := by simp [oaA, p2]
          have b2 : oaB s r₂ = 1 := by simp [oaB, p2]
          rw [a1, b1, a2, b2]
          ring
      · have hcc' : ¬ (r₁ - r₁ % 2 + 1 = r₂ - r₂ % 2 + 1) := by omega
        simp only [eq_false hcc, eq_false hcc', ↓reduceIte]
        simp
    · rw [base_orth hL hq₁ hq₂ hqq]
      simp

/-- For a prime power `q`: an orthogonal Latin hypercube with `q` runs and `p` columns gives one
with `q²` runs and `p · 2⌊(q + 1)/2⌋` columns. -/
theorem exists_couple_primePow {q p : ℕ} (hq : IsPrimePow q)
    (h : ∃ L : List (List ℤ), IsOLH q p L) :
    ∃ D : List (List ℤ), IsOLH (q * q) (p * (2 * ((q + 1) / 2))) D := by
  classical
  obtain ⟨L, hL⟩ := h
  obtain ⟨pp, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact pp.Prime := ⟨hp⟩
  let : Fintype (GaloisField pp n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField pp n) = pp ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card pp n (by omega)
  have hoa := oaF_isOA (Fintype.equivFin (GaloisField pp n))
  rw [hcard] at hoa
  exact ⟨_, couple_isOLH hoa hL⟩

end couple

end OLHCouple
