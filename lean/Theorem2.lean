import Theorem2.Examples1_52
import Theorem1
import Theorem2.Examples1
import Theorem2.Examples1_40
import Theorem2.Examples2

/-!
# Theorem 2 (exact values from circulant blocks) and Propositions 1 and 2

**Theorem 2.** (a) `k*(16) = 14`, `k*(28) = 26`, `k*(29) = 26` and `k*(40) = 38`.  (b) Orthogonal Latin
hypercubes with `n − 4` columns exist for 52 and 56 runs.  So `48 ≤ k*(52) ≤ 50` and
`52 ≤ k*(56) ≤ 53`.

As in the paper, the designs are designs of Proposition 1 (two circulant blocks with a border) and of
Proposition 2 (four circulant blocks in the Goethals–Seidel array, with a border), and the upper bounds
are those of Theorem 1.  For each design, `Theorem2/Examples1.lean`, `Examples1_40.lean` and
`Examples2.lean` give the sequences and the border, check conditions (i) to (iii) of the proposition, and
check that the rows listed in `Designs/` are the rows of the construction.
-/

namespace OLH

open OLHCirc

/-- **Proposition 1.**  `tcb q f a b V W` is the matrix with the rows `(A, B)`, `(−Bᵀ, Aᵀ)` and the
`f` border rows, where `A` and `B` are the circulant matrices with first rows `a` and `b`; `pcc q a a s`
is the periodic autocorrelation `P_a(s)`.  The hypotheses are conditions (i), (ii) and (iii). -/
theorem proposition1 (q f : ℕ) (a b V W : ℕ → ℤ)
    (h1 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range f).map V).Perm (levels (q + q + f)))
    (h1' : ((List.range q).map a ++ (List.range q).map b ++
      (List.range f).map W).Perm (levels (q + q + f)))
    (h2 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s = -((List.range f).map (fun r => V r * V r)).sum)
    (h3 : ((List.range f).map (fun r => V r * W r)).sum = 0) :
    IsOLH (q + q + f) (q + q) (tcb q f a b V W) :=
  two_circulant q f a b V W h1 h1' h2 h3

/-- **Proposition 2.**  `gs q f z a b c d k0 k1 k2 k3` is the Goethals–Seidel array of the four circulant
blocks with the `f` border rows `(k0, k1, k2, k3)` and `z` rows of zeros.  The hypotheses are
conditions (i), (ii) and (iii), with `rho` the squared length of a border column. -/
theorem proposition2 (q f z : ℕ) (a b c d k0 k1 k2 k3 : ℕ → ℤ) (rho : ℤ)
    (hp0 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range q).map (fun t => -c t) ++ (List.range q).map (fun t => -d t) ++
      (List.range f).map k0 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hp1 : ((List.range q).map a ++ (List.range q).map b ++
      (List.range q).map c ++ (List.range q).map (fun t => -d t) ++
      (List.range f).map k1 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hp2 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range q).map c ++ (List.range q).map d ++
      (List.range f).map k2 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hp3 : ((List.range q).map a ++ (List.range q).map b ++
      (List.range q).map (fun t => -c t) ++ (List.range q).map d ++
      (List.range f).map k3 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hk01 : ((List.range f).map (fun r => k0 r * k1 r)).sum = 0)
    (hk02 : ((List.range f).map (fun r => k0 r * k2 r)).sum = 0)
    (hk03 : ((List.range f).map (fun r => k0 r * k3 r)).sum = 0)
    (hk12 : ((List.range f).map (fun r => k1 r * k2 r)).sum = 0)
    (hk13 : ((List.range f).map (fun r => k1 r * k3 r)).sum = 0)
    (hk23 : ((List.range f).map (fun r => k2 r * k3 r)).sum = 0)
    (hk00 : ((List.range f).map (fun r => k0 r * k0 r)).sum = rho)
    (hk11 : ((List.range f).map (fun r => k1 r * k1 r)).sum = rho)
    (hk22 : ((List.range f).map (fun r => k2 r * k2 r)).sum = rho)
    (hk33 : ((List.range f).map (fun r => k3 r * k3 r)).sum = rho)
    (h3 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s + pcc q c c s + pcc q d d s = -rho) :
    IsOLH (q + q + q + q + f + z) (q + q + q + q) (gs q f z a b c d k0 k1 k2 k3) :=
  four_circulant q f z a b c d k0 k1 k2 k3 rho hp0 hp1 hp2 hp3 hk01 hk02 hk03 hk12 hk13 hk23 hk00 hk11 hk22 hk33 h3

/-- **Theorem 2 (a).**  `k*(16) = 14`, `k*(28) = 26`, `k*(29) = 26` and `k*(40) = 38`. -/
theorem theorem2_a : KStar 16 14 ∧ KStar 28 26 ∧ KStar 29 26 ∧ KStar 40 38 :=
  ⟨⟨⟨m16, m16_two_circulant⟩, theorem1_a (n := 16) (by norm_num) (by norm_num)⟩,
   ⟨⟨m28, m28_two_circulant⟩, theorem1_a (n := 28) (by norm_num) (by norm_num)⟩,
   ⟨⟨m29, m29_two_circulant⟩, (theorem1_b (n := 29) (by norm_num)).2.1 (Or.inl (by norm_num))⟩,
   ⟨⟨m40, m40_two_circulant⟩, theorem1_a (n := 40) (by norm_num) (by norm_num)⟩⟩

/-- **Theorem 2 (b).**  Designs with `n − 4` columns for 52 and 56 runs, and `k*(52) ≤ 50`,
`k*(56) ≤ 53`. -/
theorem theorem2_b : HasOLH 52 48 ∧ HasOLH 56 52 ∧ ColsLe 52 50 ∧ ColsLe 56 53 :=
  ⟨⟨fc52, olh_52_48_four_circulant⟩, ⟨fc56, olh_56_52_four_circulant⟩,
   theorem1_a (n := 52) (by norm_num) (by norm_num),
   theorem1_a_mod_twelve (n := 56) (by norm_num) (Or.inr (by norm_num))⟩

/-- **52 runs.**  `k*(52) = 50`: the design `m52` of the form of Proposition 1 (two circulant blocks of
order 25 and the border (11, 41), (41, −11)) has 50 columns, and Theorem 1 (a) excludes 51. -/
theorem theorem2_52 : KStar 52 50 :=
  ⟨⟨m52, m52_two_circulant⟩, theorem1_a (n := 52) (by norm_num) (by norm_num)⟩

end OLH
