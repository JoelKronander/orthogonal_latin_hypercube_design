import OLH_signs

/-!
# Lemma 2 with the designs of Theorem 2: multiples of 16 and of 28

Lemma 2 of the paper (`prod_isOLH`, `exists_prod` in `OLH_product.lean`) multiplies the run size of an
orthogonal Latin hypercube with `n₁` runs and `k` columns by `m`, given `k` mutually orthogonal columns
of signs of length `n₁`.  The Sylvester matrix of order 16 (`syl_signs`) and the Paley matrix of order
28 = 27 + 1 (`exists_paley`) supply the signs for the designs with 16 runs and 14 columns and with 28
runs and 26 columns (`kstar_16`, `kstar_28` in `OLH_many.lean`):

* `exists_olh_mul_16`: 14 orthogonal columns for every multiple of 16;
* `exists_olh_mul_28`: 26 orthogonal columns for every multiple of 28.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHTour

open OLH

/-- **14 columns for every multiple of 16.** -/
theorem exists_olh_mul_16 (m : ℕ) : ∃ D : List (List ℤ), IsOLH (16 * m) 14 D :=
  exists_prod m kstar_16.1 ⟨syl 4, orthSigns_fewer (syl_signs 4) (by norm_num)⟩

/-- **26 columns for every multiple of 28.** -/
theorem exists_olh_mul_28 (m : ℕ) : ∃ D : List (List ℤ), IsOLH (28 * m) 26 D := by
  have hq : IsPrimePow 27 := ⟨3, 3, Nat.prime_three.prime, by norm_num, by norm_num⟩
  obtain ⟨A, hA⟩ := exists_paley hq (by norm_num)
  exact exists_prod m kstar_28.1 ⟨A, orthSigns_fewer hA (by norm_num)⟩

end OLHTour
