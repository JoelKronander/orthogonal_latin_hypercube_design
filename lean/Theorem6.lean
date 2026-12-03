import Theorem6.TwoClasses
import Theorem6.General
import Remarks.UpTo400

/-!
# Theorem 6 (designs with `n − 2` columns) and Proposition 4

**Theorem 6.** Let `n ≥ 4` be even, and let `(n² − 1)/3` be a squarefree integer.  Then every
OLH(n, n − 2) attains the bound of Theorem 5: its runs split into two classes of `n/2` runs on which
every column sums to zero.  Every run has squared length `(n − 2)S/n`, two runs of the same class have
inner product `−2S/n`, and two runs of different classes are orthogonal.

Here `S = n(n² − 1)/3` is the squared length of a column, so `S/n = (n² − 1)/3`.  The statements are
written without fractions: `3 d = 2n(n² − 1)` is `d = 2S`, and `3 d = 2(n − 2)(n² − 1)` is
`d = 2S(n − 2)/n`.  The two classes are given by signs `e i = ±1`.  The proof is the one of Appendix B
of the paper; it is in `Theorem6/TwoClasses.lean`.

**Proposition 4.** Let `n ≥ 4` be even and `(n² − 1)/3 = d h²` with `d` squarefree.  For every
OLH(n, n − 2) there are odd integers `z_i` with `Σ z_i = 0` and `Σ z_i² = n h²`, orthogonal to the
columns, such that two different runs `i` and `j` are at squared distance `2S − d (z_i − z_j)²`.  So the
design either attains the bound of Theorem 5 or has two runs at squared distance at most
`2S − d (2h + 2)²`.  For `h = 1` this is Theorem 6.  The proof is in `Theorem6/General.lean`.
-/

namespace OLH

open OLHDist Finset

/-- **Theorem 6.**  Let `n ≥ 4` be even and not divisible by 3, and let `(n² − 1)/3` be squarefree.
Then the runs of every orthogonal Latin hypercube with `n` runs and `n − 2` columns carry signs
`e i = ±1`, half of each, such that

* every column sums to zero against the signs, so it sums to zero on the runs of either sign;
* every run has squared length `(n − 2)(n² − 1)/3`;
* two runs with the same sign are at squared distance `2S` and have inner product `−2(n² − 1)/3`;
* two runs with different signs are at squared distance `2S(n − 2)/n` and are orthogonal.

(If 3 divides `n`, then `(n² − 1)/3` is not an integer.) -/
theorem theorem6 {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : IsOLH n (n - 2) rows) :
    ∃ e : ℕ → ℤ, (∀ i, i < n → e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range n, e i = 0 ∧
      (∀ l, l < n - 2 → ∑ i ∈ range n, e i * ent rows i l = 0) ∧
      (∀ i, i < n →
        3 * ∑ l ∈ range (n - 2), ent rows i l * ent rows i l = ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 1)) ∧
      ∀ i j, i < n → j < n → i ≠ j →
        (e i = e j →
          3 * sqdist (rows.getD i []) (rows.getD j []) = 2 * n * ((n : ℤ) ^ 2 - 1) ∧
          3 * ∑ l ∈ range (n - 2), ent rows i l * ent rows j l = -2 * ((n : ℤ) ^ 2 - 1)) ∧
        (e i ≠ e j →
          3 * sqdist (rows.getD i []) (rows.getD j []) = 2 * ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 1) ∧
          ∑ l ∈ range (n - 2), ent rows i l * ent rows j l = 0) :=
  two_classes_olh hn h2 h3 hsf h

/-- **Theorem 6, the bound.**  Under the same hypotheses no two runs are closer than the bound of
Theorem 5, so the design attains it (and `theorem5_equality` applies). -/
theorem theorem6_attains {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (h3 : n % 3 ≠ 0) (hsf : Squarefree ((n * n - 1) / 3)) (h : IsOLH n (n - 2) rows) :
    ∀ i j, i < n → j < n → i ≠ j →
      2 * ((n - 2 : ℕ) : ℤ) * ((n : ℤ) ^ 2 - 1) ≤ 3 * sqdist (rows.getD i []) (rows.getD j []) :=
  two_classes_far hn h2 h3 hsf h

/-- **Theorem 6, what the proof uses.**  Let `x` be an integer array with `k + 2` rows and `k`
columns, with `k` even, all entries odd, and the columns mutually orthogonal with squared length
`(k + 2) A` and sum zero, where `A` is odd and squarefree.  Then there are signs `e i = ±1`, half of
each, such that every column sums to zero against `e`, and every row has squared length `k A`.  The
columns need not be permutations of the levels. -/
theorem theorem6_columns (k : ℕ) (x : ℕ → ℕ → ℤ) (A : ℤ)
    (horth : ∀ l ∈ range k, ∀ l' ∈ range k,
      ∑ i ∈ range (k + 2), x i l * x i l' = if l = l' then ((k : ℤ) + 2) * A else 0)
    (hsum : ∀ l ∈ range k, ∑ i ∈ range (k + 2), x i l = 0)
    (hk : k % 2 = 0) (hApos : 0 < A) (hAodd : A % 2 = 1) (hsf : Squarefree A)
    (hodd : ∀ i ∈ range (k + 2), ∀ l ∈ range k, x i l % 2 = 1) :
    ∃ e : ℕ → ℤ, (∀ i ∈ range (k + 2), e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range (k + 2), e i = 0 ∧
      (∀ l ∈ range k, ∑ i ∈ range (k + 2), e i * x i l = 0) ∧
      ∀ i ∈ range (k + 2), ∑ l ∈ range k, x i l * x i l = (k : ℤ) * A :=
  signs_of_squarefree k x A horth hsum hk hApos hAodd hsf hodd

set_option maxRecDepth 2000 in
/-- **Theorem 6, the run sizes up to 400.**  Of the 21 multiples of 4 up to 400 for which Theorem 1 (a)
allows `n − 2` columns (`allowed400`), `(n² − 1)/3` is squarefree for 13, namely 4, 16, 40, 52, 88, 112,
184, 196, 220, 256, 268, 292 and 304, and it is not squarefree for 28, 124, 136, 148, 244, 352, 364
and 376. -/
theorem theorem6_run_sizes :
    ∀ n ∈ allowed400, Squarefree ((n * n - 1) / 3) ↔
      n ∈ [4, 16, 40, 52, 88, 112, 184, 196, 220, 256, 268, 292, 304] := by
  intro n hn
  rw [allowed400_eq] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 3 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 10 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun hs => absurd hs (not_squarefree_of_sq_dvd _ 3 (by norm_num) (by decide)),
      fun hm => absurd hm (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 24 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 31 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 51 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 65 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun hs => absurd hs (not_squarefree_of_sq_dvd _ 5 (by norm_num) (by decide)),
      fun hm => absurd hm (by decide)⟩
  · exact ⟨fun hs => absurd hs (not_squarefree_of_sq_dvd _ 3 (by norm_num) (by decide)),
      fun hm => absurd hm (by decide)⟩
  · exact ⟨fun hs => absurd hs (not_squarefree_of_sq_dvd _ 7 (by norm_num) (by decide)),
      fun hm => absurd hm (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 107 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 114 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 128 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun hs => absurd hs (not_squarefree_of_sq_dvd _ 3 (by norm_num) (by decide)),
      fun hm => absurd hm (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 148 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 155 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 169 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => squarefree_of_forall_lt _ 176 (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨fun hs => absurd hs (not_squarefree_of_sq_dvd _ 3 (by norm_num) (by decide)),
      fun hm => absurd hm (by decide)⟩
  · exact ⟨fun hs => absurd hs (not_squarefree_of_sq_dvd _ 11 (by norm_num) (by decide)),
      fun hm => absurd hm (by decide)⟩
  · exact ⟨fun hs => absurd hs (not_squarefree_of_sq_dvd _ 5 (by norm_num) (by decide)),
      fun hm => absurd hm (by decide)⟩

/-- **Theorem 6, 52 runs.**  In every orthogonal Latin hypercube with 52 runs and 50 columns the
runs split into two classes of 26 on which every column sums to zero; every run has squared length
45050; two runs of the same class have inner product −1802, and two runs of different classes are
orthogonal.  (Theorem 2 (a) has such a design.) -/
theorem theorem6_52 {rows : List (List ℤ)} (h : IsOLH 52 50 rows) :
    ∃ e : ℕ → ℤ, (∀ i, i < 52 → e i = 1 ∨ e i = -1) ∧ ∑ i ∈ range 52, e i = 0 ∧
      (∀ l, l < 50 → ∑ i ∈ range 52, e i * ent rows i l = 0) ∧
      (∀ i, i < 52 → ∑ l ∈ range 50, ent rows i l * ent rows i l = 45050) ∧
      ∀ i j, i < 52 → j < 52 → i ≠ j →
        (e i = e j → ∑ l ∈ range 50, ent rows i l * ent rows j l = -1802) ∧
        (e i ≠ e j → ∑ l ∈ range 50, ent rows i l * ent rows j l = 0) := by
  have hsf : Squarefree ((52 * 52 - 1) / 3) :=
    squarefree_of_forall_lt _ 31 (by norm_num) (by norm_num) (by decide)
  obtain ⟨e, he, h0, hx, hlen, hd⟩ :=
    two_classes_olh (n := 52) (by norm_num) (by norm_num) (by norm_num) hsf h
  refine ⟨e, he, h0, hx, fun i hi => ?_, fun i j hi hj hij => ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · have := hlen i hi
    norm_num at this
    omega
  · have := ((hd i j hi hj hij).1 hl).2
    norm_num at this
    omega
  · exact ((hd i j hi hj hij).2 hl).2

/-- **Proposition 4, the distances.**  Let `n ≥ 4` be even and `n² − 1 = 3 d h²` with `d` squarefree.
For every orthogonal Latin hypercube with `n` runs and `n − 2` columns there are odd integers `z_i`
with `Σ z_i = 0` and `Σ z_i² = n h²`, orthogonal to the columns, such that two different runs `i` and
`j` are at squared distance `2S − d (z_i − z_j)²`. -/
theorem proposition4 {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (d h : ℕ) (hd : Squarefree d) (hA : n * n - 1 = 3 * (d * h ^ 2)) (hOLH : IsOLH n (n - 2) rows) :
    ∃ z : ℕ → ℤ, (∀ i, i < n → z i % 2 = 1) ∧ ∑ i ∈ range n, z i = 0 ∧
      ∑ i ∈ range n, z i * z i = (n : ℤ) * (h : ℤ) ^ 2 ∧
      (∀ l, l < n - 2 → ∑ i ∈ range n, z i * ent rows i l = 0) ∧
      ∀ i j, i < n → j < n → i ≠ j →
        3 * sqdist (rows.getD i []) (rows.getD j [])
          = 2 * n * ((n : ℤ) ^ 2 - 1) - 3 * d * (z i - z j) ^ 2 :=
  general_structure_olh hn h2 d h hd hA hOLH

/-- **Proposition 4, the two cases.**  Under the same hypotheses, either no two runs are closer than
the bound of Theorem 5, or two runs are at squared distance at most `2S − d (2h + 2)²`. -/
theorem proposition4_two_cases {n : ℕ} {rows : List (List ℤ)} (hn : 4 ≤ n) (h2 : n % 2 = 0)
    (d h : ℕ) (hd : Squarefree d) (hA : n * n - 1 = 3 * (d * h ^ 2)) (hOLH : IsOLH n (n - 2) rows) :
    (∀ i j, i < n → j < n → i ≠ j →
      2 * ((n - 2 : ℕ) : ℤ) * ((n : ℤ) ^ 2 - 1) ≤ 3 * sqdist (rows.getD i []) (rows.getD j [])) ∨
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧
      3 * sqdist (rows.getD i []) (rows.getD j [])
        ≤ 2 * n * ((n : ℤ) ^ 2 - 1) - 3 * d * (2 * (h : ℤ) + 2) ^ 2 :=
  gap_olh hn h2 d h hd hA hOLH

/-- **Proposition 4, 28 runs.**  Here `(n² − 1)/3 = 261 = 29 · 3²`.  Every orthogonal Latin hypercube
with 28 runs and 26 columns either attains the bound of Theorem 5, which is 13572, or has two runs at
squared distance at most 12760. -/
theorem proposition4_28 {rows : List (List ℤ)} (hOLH : IsOLH 28 26 rows) :
    (∀ i j, i < 28 → j < 28 → i ≠ j → 13572 ≤ sqdist (rows.getD i []) (rows.getD j [])) ∨
    ∃ i j, i < 28 ∧ j < 28 ∧ i ≠ j ∧ sqdist (rows.getD i []) (rows.getD j []) ≤ 12760 :=
  gap_28 hOLH

end OLH
