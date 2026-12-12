import Theorem1.SumOfTwoSquares

/-!
# Rational vectors and multiples of 4: the condition of Theorem 1 is necessary and sufficient

The completion lemma uses of a design only that its columns are mutually orthogonal, have squared
length `S` and sum to zero (`completion_rat`).  For rational vectors with these three properties the condition of
Theorem 1 for `n − 2` columns is also sufficient when 4 divides `n`:

`rat_vectors_iff`: let 4 divide `n`.  There are `n − 2` vectors with `n` rational coordinates that are
mutually orthogonal, have squared length `S = n(n² − 1)/3` and sum to zero if and only if `3(n² − 1)` is
a sum of two squares.

Proof of the converse (`exists_vectors`), which is the completion lemma read backwards.  Write
`S = α² + β² + γ² + δ²` and let `B` be the image of the all-ones vector under `quat α β γ δ`; then
`B · B = S n`.  If `3(n² − 1) = a² + b²`, the vector `A = (0, …, 0, n a/3, n b/3)` has `A · A = S n` as
well, so a reflection `ρ` takes `A` to `B` or to `−B`.  The vectors `ρ(e₁), …, ρ(e_(n−2))` are
orthonormal and orthogonal to `B`.  The map of the conjugate quaternion multiplies inner products by
`S` and undoes `quat α β γ δ` up to the factor `S` (`quat_conj`), so it takes them to `n − 2` mutually
orthogonal vectors of squared length `S` that are orthogonal to the all-ones vector.
-/

open Finset

namespace OLHCancel

open OLHDist

/-- The map of the conjugate quaternion undoes `quat` up to the factor `α² + β² + γ² + δ²`. -/
theorem quat_conj (α β γ δ : ℚ) (y : ℕ → ℚ) (t : ℕ) :
    quat α β γ δ (quat α (-β) (-γ) (-δ) y) t = (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) * y t := by
  obtain ⟨q, hq⟩ : ∃ q, t = 4 * q + t % 4 := ⟨t / 4, by omega⟩
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h
  · have e : t = 4 * q := by omega
    rw [e, quat_0, quat_0, quat_1, quat_2, quat_3]; ring
  · have e : t = 4 * q + 1 := by omega
    rw [e, quat_1, quat_0, quat_1, quat_2, quat_3]; ring
  · have e : t = 4 * q + 2 := by omega
    rw [e, quat_2, quat_0, quat_1, quat_2, quat_3]; ring
  · have e : t = 4 * q + 3 := by omega
    rw [e, quat_3, quat_0, quat_1, quat_2, quat_3]; ring

theorem dot_sub_smul (m : ℕ) (ε : ℚ) (x y z : ℕ → ℚ) :
    dot m z (fun t => x t - ε * y t) = dot m z x - ε * dot m z y := by
  unfold dot
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun t _ => by ring)

theorem dot_sub_smul_self (m : ℕ) (ε : ℚ) (x y : ℕ → ℚ) :
    dot m (fun t => x t - ε * y t) (fun t => x t - ε * y t)
      = dot m x x - 2 * ε * dot m x y + ε * ε * dot m y y := by
  unfold dot
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun t _ => by ring)

/-- **The converse of the completion lemma.**  Let `S ≠ 0` be a sum of four rational squares, let 4 divide
`m + 2`, and let `S (m + 2)` be a sum of two rational squares.  Then there are `m` vectors with `m + 2`
rational coordinates that are mutually orthogonal, have squared length `S`, and sum to zero. -/
theorem exists_vectors (m M : ℕ) (hM : m + 2 = 4 * M) (α β γ δ S a₁ a₂ : ℚ)
    (hS : α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 = S) (hS0 : S ≠ 0)
    (ha : a₁ * a₁ + a₂ * a₂ = S * ((m : ℚ) + 2)) :
    ∃ x : ℕ → ℕ → ℚ,
      (∀ l, l < m → ∀ l', l' < m → dot (m + 2) (x l) (x l') = if l = l' then S else 0) ∧
      (∀ l, l < m → ∑ i ∈ range (m + 2), x l i = 0) := by
  have hN0 : S * ((m : ℚ) + 2) ≠ 0 := by
    have : (0 : ℚ) < (m : ℚ) + 2 := by positivity
    exact mul_ne_zero hS0 this.ne'
  have hSc : α ^ 2 + (-β) ^ 2 + (-γ) ^ 2 + (-δ) ^ 2 = S := by rw [← hS]; ring
  -- the all-ones vector, its image `B`, and the vector `A` of the same squared length
  obtain ⟨one, hone⟩ : ∃ one : ℕ → ℚ, one = fun _ => 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℚ, B = quat α β γ δ one := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℚ, A = fun t => if t = m then a₁ else if t = m + 1 then a₂ else 0 :=
    ⟨_, rfl⟩
  have hAlt : ∀ t, t < m → A t = 0 := by
    intro t ht
    rw [hA]
    show (if t = m then a₁ else if t = m + 1 then a₂ else 0) = 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hAm : A m = a₁ := by
    rw [hA]
    show (if m = m then a₁ else if m = m + 1 then a₂ else 0) = a₁
    rw [ite_eq_left rfl]
  have hAm1 : A (m + 1) = a₂ := by
    rw [hA]
    show (if m + 1 = m then a₁ else if m + 1 = m + 1 then a₂ else 0) = a₂
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have h11 : dot (m + 2) one one = (m : ℚ) + 2 := by
    rw [hone]; unfold dot; simp
  have hBB : dot (m + 2) B B = S * ((m : ℚ) + 2) := by
    rw [hB, hM, dot_quat, hS, ← hM, h11]
  have hAA : dot (m + 2) A A = S * ((m : ℚ) + 2) := by
    have e0 : dot m A A = 0 :=
      sum_eq_zero (fun t ht => by rw [hAlt t (mem_range.mp ht), zero_mul])
    rw [dot_succ, dot_succ, e0, hAm, hAm1, ← ha]; ring
  -- the reflection that takes `A` to `ε B`
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, ε = if dot (m + 2) A B = S * ((m : ℚ) + 2) then -1 else 1 := ⟨_, rfl⟩
  have hεε : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hεε; norm_num at hεε
  have hne : S * ((m : ℚ) + 2) - ε * dot (m + 2) A B ≠ 0 := by
    rw [hε]
    by_cases hc : dot (m + 2) A B = S * ((m : ℚ) + 2)
    · rw [ite_eq_left hc, hc]
      intro h0
      apply hN0
      linarith
    · rw [ite_eq_right hc]
      intro h0
      apply hc
      linarith
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℚ, d = fun t => A t - ε * B t := ⟨_, rfl⟩
  have hAd : dot (m + 2) A d = S * ((m : ℚ) + 2) - ε * dot (m + 2) A B := by
    rw [hd, dot_sub_smul, hAA]
  have hdd : dot (m + 2) d d = 2 * (S * ((m : ℚ) + 2) - ε * dot (m + 2) A B) := by
    rw [hd, dot_sub_smul_self, hAA, hBB]
    linear_combination (S * ((m : ℚ) + 2)) * hεε
  have hdd0 : dot (m + 2) d d ≠ 0 := by rw [hdd]; exact mul_ne_zero (by norm_num) hne
  have hρA : ∀ t, refl (m + 2) d A t = ε * B t := by
    intro t
    have e1 : 2 * (S * ((m : ℚ) + 2) - ε * dot (m + 2) A B)
        / (2 * (S * ((m : ℚ) + 2) - ε * dot (m + 2) A B)) = 1 :=
      div_self (mul_ne_zero (by norm_num) hne)
    have e2 : d t = A t - ε * B t := by rw [hd]
    unfold refl
    rw [hAd, hdd, e1, e2]
    ring
  -- the orthonormal vectors `y l = ρ(e_l)`, which are orthogonal to `B`
  have hyy : ∀ l, l < m → ∀ l', l' < m →
      dot (m + 2) (refl (m + 2) d (ind l)) (refl (m + 2) d (ind l')) = if l = l' then 1 else 0 := by
    intro l hl l' hl'
    rw [dot_refl _ _ _ _ hdd0, dot_ind _ _ _ (by omega)]
    by_cases e : l = l'
    · subst e; rw [ind_self, ite_eq_left rfl]
    · rw [ind_ne (fun h => e h.symm), ite_eq_right e]
  have hyB : ∀ l, l < m → dot (m + 2) (refl (m + 2) d (ind l)) B = 0 := by
    intro l hl
    have e1 : dot (m + 2) (refl (m + 2) d (ind l)) (refl (m + 2) d A) = 0 := by
      rw [dot_refl _ _ _ _ hdd0, dot_comm, dot_ind _ _ _ (by omega), hAlt l hl]
    have e2 : refl (m + 2) d A = fun t => ε * B t := funext hρA
    rw [e2, dot_smul_right] at e1
    rcases mul_eq_zero.mp e1 with e3 | e3
    · exact absurd e3 hε0
    · exact e3
  -- back through the conjugate quaternion
  refine ⟨fun l => quat α (-β) (-γ) (-δ) (refl (m + 2) d (ind l)), fun l hl l' hl' => ?_,
    fun l hl => ?_⟩
  · rw [hM, dot_quat, hSc, ← hM, hyy l hl l' hl']
    split_ifs <;> simp
  · have e1 : dot (m + 2) (quat α β γ δ (quat α (-β) (-γ) (-δ) (refl (m + 2) d (ind l))))
        (quat α β γ δ one)
        = S * dot (m + 2) (quat α (-β) (-γ) (-δ) (refl (m + 2) d (ind l))) one := by
      rw [hM, dot_quat, hS]
    have e2 : quat α β γ δ (quat α (-β) (-γ) (-δ) (refl (m + 2) d (ind l)))
        = fun t => S * refl (m + 2) d (ind l) t :=
      funext (fun t => by rw [quat_conj, hS])
    have e3 : dot (m + 2) (fun t => S * refl (m + 2) d (ind l) t) (quat α β γ δ one) = 0 := by
      rw [dot_comm, dot_smul_right, dot_comm, ← hB, hyB l hl, mul_zero]
    rw [e2, e3] at e1
    have e4 : dot (m + 2) (quat α (-β) (-γ) (-δ) (refl (m + 2) d (ind l))) one = 0 := by
      rcases mul_eq_zero.mp e1.symm with e5 | e5
      · exact absurd e5 hS0
      · exact e5
    have e6 : ∑ i ∈ range (m + 2), quat α (-β) (-γ) (-δ) (refl (m + 2) d (ind l)) i
        = dot (m + 2) (quat α (-β) (-γ) (-δ) (refl (m + 2) d (ind l))) one := by
      rw [hone]
      exact sum_congr rfl (fun i _ => (mul_one _).symm)
    rw [e6, e4]

end OLHCancel

namespace OLH

open Finset OLHCancel OLHDist

/-- **Theorem 1 for rational vectors, multiples of 4.**  Let 4 divide `n`.  There are `n − 2` vectors with `n`
rational coordinates that are mutually orthogonal, have squared length `S = n(n² − 1)/3` and sum to zero
if and only if `3(n² − 1)` is a sum of two squares. -/
theorem rat_vectors_iff {n : ℕ} (hn : 4 ≤ n) (h4 : n % 4 = 0) :
    (∃ x : ℕ → ℕ → ℚ,
      (∀ l, l < n - 2 → ∀ l', l' < n - 2 →
        OLHCancel.dot n (x l) (x l') = if l = l' then ((colN n : ℤ) : ℚ) else 0) ∧
      (∀ l, l < n - 2 → ∑ i ∈ range n, x l i = 0)) ↔
    ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2 := by
  have hN : 0 < 3 * (n * n - 1) := by
    have : 16 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  constructor
  · rintro ⟨x, hxx, hx1⟩
    obtain ⟨p, q, hpq⟩ := rat_sq_add_sq_vec hn h4 x hxx hx1
    obtain ⟨u, v, z, hz, huv⟩ := law_of_rat n hpq
    rw [← cast_law n (by omega)] at huv
    exact sq_add_sq_of_law hN hz huv
  · rintro ⟨a, b, hab⟩
    obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    subst hm
    obtain ⟨M, hM⟩ : ∃ M, m + 2 = 4 * M := ⟨(m + 2) / 4, by omega⟩
    have hSpos : (0 : ℤ) < colN (m + 2) := colN_pos (m + 2) (by omega)
    have hS0 : ((colN (m + 2) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hSpos.ne'
    obtain ⟨α, β, γ, δ, hL⟩ := Nat.sum_four_squares (colN (m + 2)).toNat
    have hLq : ((α : ℚ)) ^ 2 + (β : ℚ) ^ 2 + (γ : ℚ) ^ 2 + (δ : ℚ) ^ 2 = ((colN (m + 2) : ℤ) : ℚ) := by
      have e1 : (((colN (m + 2)).toNat : ℤ)) = colN (m + 2) := Int.toNat_of_nonneg hSpos.le
      have e2 : ((α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 : ℕ) : ℤ) = colN (m + 2) := by rw [hL, e1]
      rw [← e2]; push_cast; ring
    have h3S : 3 * ((colN (m + 2) : ℤ) : ℚ) = ((m : ℚ) + 2) * (((m : ℚ) + 2) ^ 2 - 1) := by
      have := three_colN (m + 2)
      exact_mod_cast this
    have habq : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = 3 * (((m : ℚ) + 2) * ((m : ℚ) + 2) - 1) := by
      have h1 : 1 ≤ (m + 2) * (m + 2) := Nat.mul_pos (by omega) (by omega)
      have : ((3 * ((m + 2) * (m + 2) - 1) : ℕ) : ℚ) = ((a ^ 2 + b ^ 2 : ℕ) : ℚ) := by rw [hab]
      push_cast [Nat.cast_sub h1] at this
      linarith
    have e : m + 2 - 2 = m := by omega
    rw [e]
    exact exists_vectors m M hM α β γ δ _ (((m : ℚ) + 2) * a / 3) (((m : ℚ) + 2) * b / 3) hLq hS0
      (by linear_combination (((m : ℚ) + 2) ^ 2 / 9) * habq - (((m : ℚ) + 2) / 3) * h3S)

end OLH
