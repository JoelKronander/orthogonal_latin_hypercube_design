import Theorem4.All

/-!
# Theorem 4 (growth) and Lemmas 1 to 4

**Theorem 4.** (a) For every `k` there is an `N` such that `k*(n) ≥ k` for all `n ≥ N` with
`n ≢ 2 (mod 4)`.  (b) Let `q ≡ 3 (mod 4)` be a prime power with `q ≥ 11`.  Then `k*(4q²) ≥ q`.
(c) Let `k ≥ 2`.  Then `k*(n) ≥ k` for every multiple `n` of 4 with `n ≥ 1296k³`.

The proof is the one of Appendix B.3: stacking (Lemma 1), the product (Lemma 2), cubes (Lemma 3),
orthogonal arrays (Lemma 4), the lift from `m` to `4m` runs with the Paley tournament, and the Chinese
remainder theorem from Mathlib.  The files are in `Theorem4/`.
-/

namespace OLH

open OLHTour

/-- **Lemma 1 (stacking).**  Let `c ≥ 1` and `k ≤ 2^c`.  An OLH(n, k) gives an OLH(n + 2^(c+1), k). -/
theorem lemma1 (c n k : ℕ) (hc : 1 ≤ c) (hk : k ≤ 2 ^ c) (h : HasOLH n k) :
    HasOLH (n + 2 ^ (c + 1)) k :=
  stack_pow c n k hc hk h

/-- **Lemma 2 (product).**  `IsOrthSigns n₁ k A` says that `A` is an `n₁ × k` matrix of signs with
mutually orthogonal columns; `prodOLH n₁ m k L A` has the rows `(i, l)` and the entries
`A(i, j) β_l + m L(i, j)`, with `β` the levels for `m` runs. -/
theorem lemma2 {n₁ m k : ℕ} {L : List (List ℤ)} {A : ℕ → ℕ → ℤ}
    (hL : IsOLH n₁ k L) (hA : IsOrthSigns n₁ k A) : IsOLH (n₁ * m) k (prodOLH n₁ m k L A) :=
  prod_isOLH hL hA

/-- **Lemma 3 (cubes).**  Let `q ≥ 1` and let each of `1, …, m − 1` be prime to `q`.  Then
`k*(q³) ≥ ⌊m/3⌋`. -/
theorem lemma3 {q m : ℕ} (hq : 0 < q) (h : ∀ d : ℕ, 1 ≤ d → d < m → Nat.Coprime q d) :
    HasOLH (q * q * q) (m / 3) :=
  exists_cube hq h

/-- **Lemma 3 for a prime.**  For a prime `q`, `k*(q³) ≥ ⌊q/3⌋`. -/
theorem lemma3_prime {q : ℕ} (hq : q.Prime) : HasOLH (q * q * q) (q / 3) :=
  lemma3 hq.pos fun d hd1 hdq =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hdvd => absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- **Lemma 4**, in the form used in its proof: an orthogonal array of strength two with `s²` rows,
`k` columns and `s` symbols (`IsOA s k B`) gives an orthogonal Latin hypercube with `s²` runs and
`2⌊k/2⌋` columns. -/
theorem lemma4 {s k : ℕ} {B : ℕ → ℕ → ℕ} (h : IsOA s k B) : HasOLH (s * s) (2 * (k / 2)) :=
  exists_of_oa ⟨B, h⟩

/-- **Theorem 4 (a).**  For every `k`, every sufficiently large `n ≢ 2 (mod 4)` has an orthogonal
Latin hypercube with `k` columns. -/
theorem theorem4_a (k : ℕ) : ∃ N : ℕ, ∀ n : ℕ, n % 4 ≠ 2 → N ≤ n → HasOLH n k :=
  growth_all k

/-- **Theorem 4 (b).**  For a prime power `q ≡ 3 (mod 4)` with `q ≥ 11`, `k*(4q²) ≥ q`. -/
theorem theorem4_b {q : ℕ} (hq : IsPrimePow q) (h3 : q % 4 = 3) (h11 : 11 ≤ q) :
    HasOLH (4 * (q * q)) q :=
  exists_olh_four_primePow hq h3 (by omega)

/-- **Theorem 4 (c).**  For `k ≥ 2`, `k*(n) ≥ k` for every multiple `n` of 4 with `n ≥ 1296k³`. -/
theorem theorem4_c (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (h4 : n % 4 = 0) (hn : 1296 * k ^ 3 ≤ n) :
    HasOLH n k :=
  growth_four_rate k hk n h4 hn

end OLH
