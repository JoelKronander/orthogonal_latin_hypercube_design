import Theorem1
import Theorem2.Proposition1

/-!
# Theorem 2 (exact values) and Proposition 1

**Theorem 2.** `k*(13) = 9`, `k*(16) = 14`, `k*(28) = 26`, `k*(29) = 26`, `k*(33) = 30`, `k*(40) = 38`,
`k*(52) = 50` and `k*(53) = 50`.

Lean has the upper bounds, which are those of Section 3 (`theorem2_upper`), and Proposition 1, the
construction from two circulant blocks with a border.  The eight designs are tables: they are the files
`olh13_9.txt`, `olh16_14.txt`, `olh28_26.txt`, `olh29_26.txt`, `olh33_30.txt`, `olh40_38.txt`,
`olh52_50.txt` and `olh53_50.txt` in `../designs`, and
the program `check_designs.py` there checks each against the definition with exact integer arithmetic.
The design with 13 runs has no circulant structure; the program rebuilds the other seven from their
sequences by the formulas of Proposition 1.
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

/-- **Theorem 2, the upper bounds.**  `k*(13) ≤ 9`, `k*(16) ≤ 14`, `k*(28) ≤ 26`, `k*(29) ≤ 26`,
`k*(33) ≤ 30`, `k*(40) ≤ 38`, `k*(52) ≤ 50` and `k*(53) ≤ 50`, all from Section 3: Theorem 1 for 16, 28,
40 and 52 runs, the class 5 modulo 8 for 29 and 53 runs, and the bounds for 13 and for 33 runs.  The
designs that attain them are checked by a program (`../designs/check_designs.py`). -/
theorem theorem2_upper : ColsLe 13 9 ∧ ColsLe 16 14 ∧ ColsLe 28 26 ∧ ColsLe 29 26 ∧ ColsLe 33 30 ∧
    ColsLe 40 38 ∧ ColsLe 52 50 ∧ ColsLe 53 50 :=
  ⟨thirteen_runs_bound,
   (theorem1 (n := 16) (by norm_num) (by norm_num)).1,
   (theorem1 (n := 28) (by norm_num) (by norm_num)).1,
   five_mod_eight_bound (n := 29) (by norm_num),
   thirty_three_runs_bound,
   (theorem1 (n := 40) (by norm_num) (by norm_num)).1,
   (theorem1 (n := 52) (by norm_num) (by norm_num)).1,
   five_mod_eight_bound (n := 53) (by norm_num)⟩

end OLH
