import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.IsPrimePow
import OLH_maximin
import RuleLatin
import OLH_paley

/-!
# Orthogonal columns of signs of length `4 · 9^j`, without a Hadamard matrix of that order

Proposition 4 (the product) needs a matrix of signs with `N` rows and `K` mutually orthogonal
columns.  For `N = 4 v²` with `v = 3^j`, `j ≥ 3` odd, and `K = 2^c ≤ v`, such a matrix is built
here from two classical families, stacked on each other:

* the Paley matrix of order `v + 1` (`pal`, `pal_signs`), from the Paley tournament of
  `OLH_paley.lean`;
* the Sylvester matrix of order `2^c` (`syl`, `syl_signs`), from the contrasts of `RuleSum.lean`.

Columns of signs that are orthogonal on each of two sets of rows are orthogonal on their union
(`orthSigns_stack`), and a matrix can be repeated (`orthSigns_rep`).  Because
`(v + 1)/4` is odd, there are `t` and `M` with `t (v + 1) + M 2^c = 4 v²` (`exists_split`).

`exists_signs`: for `c ≥ 2` and `2^c ≤ 3^(2m+3)` there are `2^c` mutually orthogonal columns
of signs of length `4 · (3^(2m+3))²`.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

open Finset

namespace OLHTour

open OLH

/-! ## Stacking and repeating -/

/-- Fewer columns. -/
theorem orthSigns_fewer {N K K' : ℕ} {A : ℕ → ℕ → ℤ} (h : IsOrthSigns N K A) (hK : K' ≤ K) :
    IsOrthSigns N K' A :=
  ⟨fun i hi j hj => h.1 i hi j (by omega),
    fun j₁ h₁ j₂ h₂ hne => h.2 j₁ (by omega) j₂ (by omega) hne⟩

/-- One matrix on top of another. -/
def stackSigns (N₁ : ℕ) (A B : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i < N₁ then A i j else B (i - N₁) j

theorem orthSigns_stack {N₁ N₂ K : ℕ} {A B : ℕ → ℕ → ℤ} (hA : IsOrthSigns N₁ K A)
    (hB : IsOrthSigns N₂ K B) : IsOrthSigns (N₁ + N₂) K (stackSigns N₁ A B) := by
  refine ⟨fun i hi j hj => ?_, fun j₁ h₁ j₂ h₂ hne => ?_⟩
  · unfold stackSigns
    by_cases h : i < N₁
    · simp only [h, ↓reduceIte]
      exact hA.1 i h j hj
    · simp only [h, ↓reduceIte]
      exact hB.1 (i - N₁) (by omega) j hj
  · rw [sumTo_eq, Finset.sum_range_add]
    have e1 : ∑ x ∈ range N₁, stackSigns N₁ A B x j₁ * stackSigns N₁ A B x j₂
        = ∑ x ∈ range N₁, A x j₁ * A x j₂ := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.mem_range.mp hx
      simp only [stackSigns, hx', ↓reduceIte]
    have e2 : ∑ x ∈ range N₂, stackSigns N₁ A B (N₁ + x) j₁ * stackSigns N₁ A B (N₁ + x) j₂
        = ∑ x ∈ range N₂, B x j₁ * B x j₂ := by
      apply Finset.sum_congr rfl
      intro x _
      have h : ¬ N₁ + x < N₁ := by omega
      simp only [stackSigns, h, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [e1, e2, ← sumTo_eq, ← sumTo_eq, hA.2 j₁ h₁ j₂ h₂ hne, hB.2 j₁ h₁ j₂ h₂ hne]
    rfl

/-- A matrix repeated `r` times. -/
theorem orthSigns_rep {N K : ℕ} {A : ℕ → ℕ → ℤ} (hN : 0 < N) (hA : IsOrthSigns N K A) (r : ℕ) :
    IsOrthSigns (r * N) K (fun i j => A (i % N) j) := by
  refine ⟨fun i _ j hj => hA.1 (i % N) (Nat.mod_lt _ hN) j hj, fun j₁ h₁ j₂ h₂ hne => ?_⟩
  rw [sumTo_eq]
  have key : ∀ r : ℕ, ∑ i ∈ range (r * N), A (i % N) j₁ * A (i % N) j₂ = 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
        have e : ∑ x ∈ range N, A ((r * N + x) % N) j₁ * A ((r * N + x) % N) j₂
            = ∑ x ∈ range N, A x j₁ * A x j₂ := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx' := Finset.mem_range.mp hx
          have hm : (r * N + x) % N = x := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx']
          rw [hm]
        rw [e, ← sumTo_eq]
        exact hA.2 j₁ h₁ j₂ h₂ hne
  exact key r

/-! ## The Paley matrix of order `v + 1` -/

/-- The Paley matrix of a doubly regular tournament: a first row of ones, a first column of
minus ones below it, and `S + I`. -/
def pal (S : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i = 0 then 1 else if j = 0 then -1 else S (i - 1) (j - 1) + (if i = j then 1 else 0)

theorem sum_delta (v j : ℕ) (hj : j < v) :
    ∑ x ∈ range v, (if x = j then (1 : ℤ) else 0) = 1 := by
  rw [Finset.sum_ite_eq']
  simp [hj]

theorem pal_signs {v : ℕ} {S : ℕ → ℕ → ℤ} (h : IsDRT v S) :
    IsOrthSigns (v + 1) (v + 1) (pal S) := by
  refine ⟨fun i hi j hj => ?_, fun j₁ h₁ j₂ h₂ hne => ?_⟩
  · unfold pal
    by_cases hi0 : i = 0
    · simp [hi0]
    · by_cases hj0 : j = 0
      · simp [hi0, hj0]
      · simp only [hi0, hj0, ↓reduceIte]
        by_cases hij : i = j
        · subst hij
          rw [h.diag (i - 1) (by omega)]
          simp
        · simp only [hij, ↓reduceIte, add_zero]
          exact h.pm (i - 1) (j - 1) (by omega) (by omega) (by omega)
  · rw [sumTo_eq, Finset.sum_range_succ']
    have h0 : pal S 0 j₁ * pal S 0 j₂ = 1 := by simp [pal]
    rw [h0]
    -- the three cases: one of the columns is the first, or neither
    rcases Nat.eq_zero_or_pos j₁ with hz1 | hp1
    · -- j₁ = 0, j₂ = b + 1
      obtain ⟨b, rfl⟩ : ∃ b, j₂ = b + 1 := ⟨j₂ - 1, by omega⟩
      subst hz1
      have e : ∀ x ∈ range v, pal S (x + 1) 0 * pal S (x + 1) (b + 1)
          = -(S x b) - (if x = b then (1 : ℤ) else 0) := by
        intro x _
        simp only [pal, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          Nat.add_right_cancel_iff]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        h.colsum b (by omega), sum_delta v b (by omega)]
      norm_num
    · obtain ⟨a, rfl⟩ : ∃ a, j₁ = a + 1 := ⟨j₁ - 1, by omega⟩
      rcases Nat.eq_zero_or_pos j₂ with hz2 | hp2
      · subst hz2
        have e : ∀ x ∈ range v, pal S (x + 1) (a + 1) * pal S (x + 1) 0
            = -(S x a) - (if x = a then (1 : ℤ) else 0) := by
          intro x _
          simp only [pal, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            Nat.add_right_cancel_iff]
          ring
        rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          h.colsum a (by omega), sum_delta v a (by omega)]
        norm_num
      · obtain ⟨b, rfl⟩ : ∃ b, j₂ = b + 1 := ⟨j₂ - 1, by omega⟩
        have ha : a < v := by omega
        have hb : b < v := by omega
        have hab : a ≠ b := by omega
        have e : ∀ x ∈ range v, pal S (x + 1) (a + 1) * pal S (x + 1) (b + 1)
            = S x a * S x b + S x a * (if x = b then (1 : ℤ) else 0)
              + S x b * (if x = a then (1 : ℤ) else 0)
              + (if x = a then (1 : ℤ) else 0) * (if x = b then (1 : ℤ) else 0) := by
          intro x _
          simp only [pal, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            Nat.add_right_cancel_iff]
          ring
        have ez : ∑ x ∈ range v,
            (if x = a then (1 : ℤ) else 0) * (if x = b then (1 : ℤ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          by_cases hxa : x = a
          · have hxb : x ≠ b := by omega
            simp [hxb]
          · simp [hxa]
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, h.colprod a b ha hb hab, sum_mul_delta v b hb,
          sum_mul_delta v a ha, ez, h.skew a b ha hb]
        ring

/-! ## The Sylvester matrix of order `2^c` -/

/-- The bit vector with the number `i`. -/
def bitsOf (c i : ℕ) : List Bool := (allBits c).getD i []

/-- The Sylvester matrix: the contrasts of the two-level factorial design. -/
def syl (c i j : ℕ) : ℤ := chi (bitsOf c j) (bitsOf c i)

theorem length_bitsOf {c i : ℕ} (hi : i < 2 ^ c) : (bitsOf c i).length = c := by
  have hl : i < (allBits c).length := by rw [length_allBits]; exact hi
  unfold bitsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact (mem_allBits c _).mp (List.getElem_mem hl)

theorem bitsOf_inj {c i j : ℕ} (hi : i < 2 ^ c) (hj : j < 2 ^ c) (h : bitsOf c i = bitsOf c j) :
    i = j := by
  have hli : i < (allBits c).length := by rw [length_allBits]; exact hi
  have hlj : j < (allBits c).length := by rw [length_allBits]; exact hj
  unfold bitsOf at h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli,
    List.getElem?_eq_getElem hlj, Option.getD_some, Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff (nodup_allBits c)).mp h

theorem lsum_eq_list_sum : ∀ l : List ℤ, lsum l = l.sum
  | [] => rfl
  | a :: l => by rw [lsum, lsum_eq_list_sum l, List.sum_cons]

theorem sum_bits (c : ℕ) (Φ : List Bool → ℤ) :
    ∑ i ∈ range (2 ^ c), Φ (bitsOf c i) = lsum ((allBits c).map Φ) := by
  rw [lsum_eq_list_sum, ← OLHDist.list_sum_range]
  congr 1
  conv_rhs => rw [← OLHDist.range_map_getD (allBits c) []]
  rw [List.map_map, length_allBits]
  rfl

theorem syl_signs (c : ℕ) : IsOrthSigns (2 ^ c) (2 ^ c) (syl c) := by
  refine ⟨fun i _ j _ => ?_, fun j₁ h₁ j₂ h₂ hne => ?_⟩
  · unfold syl chi
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [sumTo_eq]
    have e := sum_bits c (fun x => chi (bitsOf c j₁) x * chi (bitsOf c j₂) x)
    have hne' : bitsOf c j₁ ≠ bitsOf c j₂ := fun hh => hne (bitsOf_inj h₁ h₂ hh)
    rw [chi_sum c _ _ (length_bitsOf h₁) (length_bitsOf h₂)] at e
    simp only [hne', ↓reduceIte] at e
    exact e

/-! ## The split of `4 v²` -/

theorem three_pow_mod_eight (m : ℕ) : 3 ^ (2 * m + 3) % 8 = 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have e : 3 ^ (2 * (m + 1) + 3) = 3 ^ (2 * m + 3) * 9 := by
        rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by ring, pow_add]
        norm_num
      omega

/-- `4 v²` is `t` times `v + 1` plus a multiple of `2^c`, for `v = 3^(2m+3) ≥ 2^c`. -/
theorem exists_split (m c : ℕ) (hc : 2 ≤ c) (hK : 2 ^ c ≤ 3 ^ (2 * m + 3)) :
    ∃ t M : ℕ, t * (3 ^ (2 * m + 3) + 1) + M * 2 ^ c
      = 4 * (3 ^ (2 * m + 3) * 3 ^ (2 * m + 3)) := by
  have h8 := three_pow_mod_eight m
  generalize 3 ^ (2 * m + 3) = v at *
  obtain ⟨w, hw⟩ : ∃ w, v + 1 = 4 * w := ⟨(v + 1) / 4, by omega⟩
  have hwodd : w % 2 = 1 := by omega
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  have hpow : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; ring
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨0, v * v, by norm_num; ring⟩
  · have hk1 : 1 < 2 ^ d := Nat.one_lt_two_pow (by omega)
    have hcop : Nat.Coprime w (2 ^ d) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hk1
    -- t = v² u mod 2^d
    have htlt : (v * v * u) % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by omega)
    have hmod : (v * v * u) % 2 ^ d * w ≡ v * v [MOD 2 ^ d] := by
      have h1 : (v * v * u) % 2 ^ d ≡ v * v * u [MOD 2 ^ d] := Nat.mod_modEq _ _
      have h2 : (v * v * u) % 2 ^ d * w ≡ v * v * u * w [MOD 2 ^ d] := h1.mul_right w
      have h3 : w * u ≡ 1 [MOD 2 ^ d] := by
        unfold Nat.ModEq
        rw [hu, Nat.mod_eq_of_lt hk1]
      have h4 : v * v * (w * u) ≡ v * v * 1 [MOD 2 ^ d] := h3.mul_left (v * v)
      have e5 : v * v * u * w = v * v * (w * u) := by ring
      rw [e5] at h2
      rw [mul_one] at h4
      exact h2.trans h4
    have hle : (v * v * u) % 2 ^ d * w ≤ v * v := by
      have ha : (v * v * u) % 2 ^ d * w ≤ 2 ^ d * w := Nat.mul_le_mul_right w (le_of_lt htlt)
      have hb : 4 * 2 ^ d ≤ v := by rw [← hpow]; exact hK
      nlinarith
    obtain ⟨M, hM⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    refine ⟨(v * v * u) % 2 ^ d, M, ?_⟩
    have hsub : v * v = (v * v * u) % 2 ^ d * w + 2 ^ d * M := by omega
    rw [hw, hpow]
    nlinarith

/-! ## The columns of signs -/

/-- A doubly regular tournament of order `q` for every prime power `q ≡ 3 (mod 4)`. -/
theorem exists_drt_primePow {q : ℕ} (hq : IsPrimePow q) (h3 : q % 4 = 3) :
    ∃ S : ℕ → ℕ → ℤ, IsDRT q S := by
  classical
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℤ, IsDRT (Fintype.card (GaloisField p n)) S :=
    ⟨_, paley_isDRT (by rw [hcard]; exact h3) (Fintype.equivFin (GaloisField p n))⟩
  rw [hcard] at hS
  exact ⟨S, hS⟩

/-- A Hadamard matrix of order `q + 1` for every prime power `q ≡ 3 (mod 4)` (Paley). -/
theorem exists_paley {q : ℕ} (hq : IsPrimePow q) (h3 : q % 4 = 3) :
    ∃ A : ℕ → ℕ → ℤ, IsOrthSigns (q + 1) (q + 1) A := by
  obtain ⟨S, hS⟩ := exists_drt_primePow hq h3
  exact ⟨pal S, pal_signs hS⟩

/-- **The columns of signs for Theorem 7 (b).**  For `c ≥ 2` and `2^c ≤ v = 3^(2m+3)` there are
`2^c` mutually orthogonal columns of signs of length `4 v²`. -/
theorem exists_signs (m c : ℕ) (hc : 2 ≤ c) (hK : 2 ^ c ≤ 3 ^ (2 * m + 3)) :
    ∃ A : ℕ → ℕ → ℤ,
      IsOrthSigns (4 * (3 ^ (2 * m + 3) * 3 ^ (2 * m + 3))) (2 ^ c) A := by
  obtain ⟨t, M, hsplit⟩ := exists_split m c hc hK
  have h3 : 3 ^ (2 * m + 3) % 4 = 3 := by
    have := three_pow_mod_eight m
    omega
  obtain ⟨P, hP⟩ := exists_paley (Nat.prime_three.isPrimePow.pow (by omega : 2 * m + 3 ≠ 0)) h3
  have hP' : IsOrthSigns (3 ^ (2 * m + 3) + 1) (2 ^ c) P := orthSigns_fewer hP (by omega)
  have h1 := orthSigns_rep (Nat.succ_pos _) hP' t
  have h2 := orthSigns_rep (Nat.two_pow_pos c) (syl_signs c) M
  have h := orthSigns_stack h1 h2
  rw [hsplit] at h
  exact ⟨_, h⟩

end OLHTour
