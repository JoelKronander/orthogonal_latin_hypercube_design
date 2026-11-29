import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic.GCongr
import OLH_growth
import OLH_paley

/-!
# Theorem 7 with a rate: `K` orthogonal columns for every multiple of 4 from `162 K³` on

`growth_four_cubic`: let `K = 2^c` with `c ≥ 2`.  Every multiple of 4 that is at least
`162 K³` is the run size of an orthogonal Latin hypercube with `K` columns.
`growth_four_rate`: for every `k ≥ 2`, every multiple of 4 that is at least `1296 k³` is the
run size of an orthogonal Latin hypercube with `k` columns.

Both are proved from one hypothesis, `TurynSigns`: for every odd `j ≥ 3` there are `3^j`
mutually orthogonal columns of signs of length `4 · 9^j`.  A Hadamard matrix of order
`4 · 9^j` gives them; such matrices exist for every `j ≥ 1` (Turyn 1984).  That theorem is
not in Lean.

Everything between the hypothesis and the conclusion is checked:

* `exists_olh_four_primePow`: for every prime power `q ≡ 3 (mod 4)` with `q ≥ 11` there is an
  orthogonal Latin hypercube with `4 q²` runs and `q` columns.  The field with `q` elements
  is Mathlib's `GaloisField`; it gives the Paley tournament (`paley_isDRT`) and the design
  with `q²` runs and `q` columns (`exists_olh_sq`), and `exists_olh_four_sq` lifts it to
  `4 q²` runs.  `exists_olh_four_nine` is the case `q = 3^j`, `j ≥ 3` odd.
* `growth_four_base` (`OLH_growth.lean`): Propositions 1 and 4 turn a design with
  `N ≡ 4 (mod 8)` runs and `K ≤ 2^c` columns, with `K` columns of signs of length `N`, into
  designs with `K` columns for every multiple of 4 from `N 2^(c-1)` on.
* `exists_pow`: an odd power `v` of 3 with `K ≤ v < 9 K`, so that `4 v² 2^(c-1) < 162 K³`.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHTour

open OLH

theorem three_pow_odd (m : ℕ) : 3 ^ (2 * m + 3) % 4 = 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have e : 3 ^ (2 * (m + 1) + 3) = 3 ^ (2 * m + 3) * 9 := by
        rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by ring, pow_add]
        norm_num
      omega

/-- **`k*(4 q²) ≥ q`** for every prime power `q ≡ 3 (mod 4)` with `q ≥ 11`. -/
theorem exists_olh_four_primePow {q : ℕ} (hq : IsPrimePow q) (h3 : q % 4 = 3) (h10 : 10 ≤ q) :
    ∃ D : List (List ℤ), IsOLH (4 * (q * q)) q D := by
  classical
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n (by omega)
  have h := exists_olh_four_sq
    (paley_isDRT (by rw [hcard]; exact h3) (Fintype.equivFin (GaloisField p n)))
    (by rw [hcard]; exact h10)
    (exists_olh_sq (Fintype.equivFin (GaloisField p n)) (by rw [hcard]; omega))
  rw [hcard] at h
  exact h

/-- For `v = 3^(2m+3)`: an orthogonal Latin hypercube with `4 v²` runs and `v` columns. -/
theorem exists_olh_four_nine (m : ℕ) :
    ∃ D : List (List ℤ),
      IsOLH (4 * (3 ^ (2 * m + 3) * 3 ^ (2 * m + 3))) (3 ^ (2 * m + 3)) D := by
  have h27 : 3 ^ 3 ≤ 3 ^ (2 * m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact exists_olh_four_primePow (Nat.prime_three.isPrimePow.pow (by omega)) (three_pow_odd m)
    (by omega)

/-- An odd power of 3, at least 27, between `K` and `9 K`. -/
theorem exists_pow (K : ℕ) (hK : 4 ≤ K) : ∃ m, K ≤ 3 ^ (2 * m + 3) ∧ 3 ^ (2 * m + 3) < 9 * K := by
  classical
  have hex : ∃ m, K ≤ 3 ^ (2 * m + 3) :=
    ⟨K, le_of_lt (lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 3))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    norm_num
    omega
  · have hmin := Nat.find_min hex (Nat.sub_one_lt (by omega) : Nat.find hex - 1 < Nat.find hex)
    have e : 3 ^ (2 * Nat.find hex + 3) = 3 ^ (2 * (Nat.find hex - 1) + 3) * 9 := by
      rw [show 2 * Nat.find hex + 3 = (2 * (Nat.find hex - 1) + 3) + 2 by omega, pow_add]
      norm_num
    omega

/-- The classical input: for every odd `j ≥ 3`, `3^j` orthogonal columns of signs of length
`4 · 9^j` (from a Hadamard matrix of order `4 · 9^j`; Turyn 1984). -/
def TurynSigns : Prop :=
  ∀ m : ℕ, ∃ A : ℕ → ℕ → ℤ,
    IsOrthSigns (4 * (3 ^ (2 * m + 3) * 3 ^ (2 * m + 3))) (3 ^ (2 * m + 3)) A

/-- **Theorem 7 with a rate, for powers of 2.** -/
theorem growth_four_cubic (hT : TurynSigns) (c : ℕ) (hc : 2 ≤ c) (n : ℕ) (h4 : n % 4 = 0)
    (hn : 162 * (2 ^ c) ^ 3 ≤ n) : ∃ D : List (List ℤ), IsOLH n (2 ^ c) D := by
  have hK4 : 4 ≤ 2 ^ c := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  obtain ⟨m, hm1, hm2⟩ := exists_pow (2 ^ c) hK4
  have hD : ∃ D : List (List ℤ),
      IsOLH (4 * (3 ^ (2 * m + 3) * 3 ^ (2 * m + 3))) (2 ^ c) D :=
    exists_fewer hm1 (exists_olh_four_nine m)
  obtain ⟨A, hA⟩ := hT m
  have hA' : ∃ A : ℕ → ℕ → ℤ,
      IsOrthSigns (4 * (3 ^ (2 * m + 3) * 3 ^ (2 * m + 3))) (2 ^ c) A :=
    ⟨A, fun i hi j hj => hA.1 i hi j (by omega),
      fun j₁ h₁ j₂ h₂ hne => hA.2 j₁ (by omega) j₂ (by omega) hne⟩
  have hN : (4 * (3 ^ (2 * m + 3) * 3 ^ (2 * m + 3))) % 8 = 4 := by
    have hv4 := three_pow_odd m
    have hv2 : 3 ^ (2 * m + 3) % 2 = 1 := by omega
    have hsq : (3 ^ (2 * m + 3) * 3 ^ (2 * m + 3)) % 2 = 1 := by rw [Nat.mul_mod, hv2]
    omega
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  apply growth_four_base hN (le_refl _) hD hA' n h4
  have h1 : 3 ^ (2 * m + 3) * 3 ^ (2 * m + 3) ≤ (9 * 2 ^ (k + 1)) * (9 * 2 ^ (k + 1)) :=
    Nat.mul_le_mul (le_of_lt hm2) (le_of_lt hm2)
  calc 4 * (3 ^ (2 * m + 3) * 3 ^ (2 * m + 3)) * 2 ^ k
      ≤ 4 * ((9 * 2 ^ (k + 1)) * (9 * 2 ^ (k + 1))) * 2 ^ k := by gcongr
    _ = 162 * (2 ^ (k + 1)) ^ 3 := by ring
    _ ≤ n := hn

/-- **Theorem 7 with a rate.**  `k` orthogonal columns for every multiple of 4 from
`1296 k³` on. -/
theorem growth_four_rate (hT : TurynSigns) (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (h4 : n % 4 = 0)
    (hn : 1296 * k ^ 3 ≤ n) : ∃ D : List (List ℤ), IsOLH n k D := by
  classical
  obtain ⟨c, hc, h1, h2⟩ : ∃ c, 2 ≤ c ∧ k ≤ 2 ^ c ∧ 2 ^ c ≤ 2 * k := by
    have hex : ∃ c, k ≤ 2 ^ c := ⟨k, le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))⟩
    by_cases hlt : Nat.find hex < 2
    · have hs := Nat.find_spec hex
      have hle : 2 ^ Nat.find hex ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      refine ⟨2, le_refl _, ?_, ?_⟩ <;> norm_num <;> omega
    · have hmin := Nat.find_min hex
        (Nat.sub_one_lt (by omega) : Nat.find hex - 1 < Nat.find hex)
      have e : 2 ^ Nat.find hex = 2 ^ (Nat.find hex - 1) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      exact ⟨Nat.find hex, by omega, Nat.find_spec hex, by omega⟩
  apply exists_fewer h1 (growth_four_cubic hT c hc n h4 ?_)
  calc 162 * (2 ^ c) ^ 3 ≤ 162 * (2 * k) ^ 3 := by gcongr
    _ = 1296 * k ^ 3 := by ring
    _ ≤ n := hn

end OLHTour
