import Theorem6.TwoClasses

/-!
# The runs modulo a prime (remark after Theorem 6)

In the situation of Theorem 6 let `p` be a prime that divides `A = (n² − 1)/3`.  All inner products of
two runs are multiples of `A`, and the squared length `S = nA` of a column is divisible by `p` exactly
once.  So for integer coefficients `z`:

  the combination `Σ z_l · (column l)` vanishes modulo `p`
    if and only if `z` is, modulo `p`, an integer combination of the runs.

In the language of codes: modulo `p` the runs generate a code of length `n − 2` that is equal to its
dual (`self_dual_mod_p`).
-/

open Finset

namespace OLHDist

theorem self_dual_mod_p {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : OLH.IsOLH n (n - 2) rows)
    {p : ℕ} (hp : p.Prime) (hpA : p ∣ (n * n - 1) / 3) (z : ℕ → ℤ) :
    (∀ i, i < n → (p : ℤ) ∣ ∑ l ∈ range (n - 2), ent rows i l * z l) ↔
      ∃ y : ℕ → ℤ, ∀ l, l < n - 2 → (p : ℤ) ∣ z l - ∑ i ∈ range n, y i * ent rows i l := by
  obtain ⟨e, -, -, -, hrow, hpair⟩ := two_classes_olh hn h2 h3 hsf h
  obtain ⟨A, hA⟩ : ∃ A : ℕ, n * n - 1 = 3 * A := by
    have hm := Nat.mul_mod n n 3
    have h3' : n % 3 = 1 ∨ n % 3 = 2 := by omega
    have h1 : (n * n) % 3 = 1 := by rcases h3' with e | e <;> rw [e] at hm <;> omega
    exact ⟨(n * n - 1) / 3, by omega⟩
  have hdiv : (n * n - 1) / 3 = A := by omega
  rw [hdiv] at hsf hpA
  have h16 : 16 ≤ n * n := Nat.mul_le_mul hn hn
  have hAZ : 3 * (A : ℤ) = (n : ℤ) ^ 2 - 1 := by
    have e1 : ((3 * A : ℕ) : ℤ) = ((n * n - 1 : ℕ) : ℤ) := by rw [hA]
    rw [Nat.cast_sub (by omega)] at e1
    push_cast at e1
    linarith
  have hcol : colN n = (n : ℤ) * A := by
    have h3c := three_colN n
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    rw [h3c, ← hAZ]; ring
  have hpZ : (p : ℤ) ∣ (A : ℤ) := by exact_mod_cast hpA
  -- every inner product of two runs is a multiple of `A`
  have hG : ∀ i, i < n → ∀ j, j < n →
      (p : ℤ) ∣ ∑ l ∈ range (n - 2), ent rows i l * ent rows j l := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      have e1 := hrow i hi
      have e2 : ∑ l ∈ range (n - 2), ent rows i l * ent rows i l = ((n : ℤ) - 2) * A := by
        apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
        rw [e1, ← hAZ]; ring
      rw [e2]; exact Dvd.dvd.mul_left hpZ _
    · obtain ⟨hs, hd⟩ := hpair i j hi hj hij
      by_cases hee : e i = e j
      · have e1 := (hs hee).2
        have e2 : ∑ l ∈ range (n - 2), ent rows i l * ent rows j l = -2 * A := by
          apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
          rw [e1, ← hAZ]; ring
        rw [e2]; exact Dvd.dvd.mul_left hpZ _
      · rw [(hd hee).2]; exact dvd_zero _
  constructor
  · intro hz
    obtain ⟨A', hA'⟩ := hpA
    have hpA' : ¬ p ∣ A' := by
      rintro ⟨c, hc⟩
      have hpp : p * p ∣ A := ⟨c, by rw [hA', hc]; ring⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hpp))
    have hpn : ¬ p ∣ n := by
      intro hd
      have h1 : p ∣ n * n := Dvd.dvd.mul_left hd n
      have h2' : p ∣ n * n - 1 := by rw [hA, hA']; exact ⟨3 * A', by ring⟩
      have h3' := Nat.dvd_sub h1 h2'
      have e1 : n * n - (n * n - 1) = 1 := by omega
      rw [e1] at h3'
      exact hp.ne_one (Nat.dvd_one.mp h3')
    have hcop : IsCoprime ((n * A' : ℕ) : ℤ) (p : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun hd => (hp.dvd_mul.mp hd).elim hpn hpA'))
    obtain ⟨c, d, hcd⟩ := hcop
    have hcolp : colN n = (p : ℤ) * ((n * A' : ℕ) : ℤ) := by
      rw [hcol, hA']; push_cast; ring
    have horth := olh_orth h
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨fun i => c * ((∑ l ∈ range (n - 2), ent rows i l * z l) / (p : ℤ)), ?_⟩
    intro l hl
    have e1 : ∑ i ∈ range n, ent rows i l * ∑ l' ∈ range (n - 2), ent rows i l' * z l'
        = colN n * z l := by
      simp only [mul_sum]
      rw [sum_comm]
      have hin : ∀ l' ∈ range (n - 2), ∑ i ∈ range n, ent rows i l * (ent rows i l' * z l')
          = (if l = l' then colN n else 0) * z l' := by
        intro l' hl'
        rw [← horth l (mem_range.mpr hl) l' hl', sum_mul]
        exact sum_congr rfl (fun i _ => by ring)
      rw [sum_congr rfl hin]
      simp [hl]
    have e2 : ∀ i ∈ range n, ∑ l' ∈ range (n - 2), ent rows i l' * z l'
        = (p : ℤ) * ((∑ l' ∈ range (n - 2), ent rows i l' * z l') / (p : ℤ)) := by
      intro i hi
      exact (Int.mul_ediv_cancel' (hz i (mem_range.mp hi))).symm
    have e3 : ((n * A' : ℕ) : ℤ) * z l
        = ∑ i ∈ range n,
            ((∑ l' ∈ range (n - 2), ent rows i l' * z l') / (p : ℤ)) * ent rows i l := by
      apply mul_left_cancel₀ hp0
      rw [← mul_assoc, ← hcolp, ← e1, mul_sum]
      apply sum_congr rfl
      intro i hi
      conv_lhs => rw [e2 i hi]
      ring
    have e5 : ∑ i ∈ range n,
          c * ((∑ l' ∈ range (n - 2), ent rows i l' * z l') / (p : ℤ)) * ent rows i l
        = c * (((n * A' : ℕ) : ℤ) * z l) := by
      rw [e3, mul_sum]; exact sum_congr rfl (fun i _ => by ring)
    show (p : ℤ) ∣ z l - ∑ i ∈ range n,
      c * ((∑ l' ∈ range (n - 2), ent rows i l' * z l') / (p : ℤ)) * ent rows i l
    rw [e5]
    exact ⟨d * z l, by linear_combination (-(z l)) * hcd⟩
  · rintro ⟨y, hy⟩ i hi
    have e2 : ∑ j ∈ range n, y j * ∑ l ∈ range (n - 2), ent rows i l * ent rows j l
        = ∑ l ∈ range (n - 2), ent rows i l * ∑ j ∈ range n, y j * ent rows j l := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun l _ => sum_congr rfl (fun j _ => by ring))
    have e1 : ∑ l ∈ range (n - 2), ent rows i l * z l
        = ∑ l ∈ range (n - 2), ent rows i l * (z l - ∑ j ∈ range n, y j * ent rows j l)
          + ∑ j ∈ range n, y j * ∑ l ∈ range (n - 2), ent rows i l * ent rows j l := by
      rw [e2, ← sum_add_distrib]
      exact sum_congr rfl (fun l _ => by ring)
    rw [e1]
    apply dvd_add
    · exact dvd_sum (fun l hl => Dvd.dvd.mul_left (hy l (mem_range.mp hl)) _)
    · exact dvd_sum (fun j hj => Dvd.dvd.mul_left (hG i hi j (mem_range.mp hj)) _)

end OLHDist
