#!/bin/sh
# Builds the Lean files that use Mathlib (tag v4.36.0) with lake:
#   OLH_dirichlet.lean    growth_odd_unconditional   (Theorem 6 with no hypothesis)
#   OLH_primitive.lean    rule_all, kstar_rule_all   (Theorem 4 for every m = 2^k, k >= 2, with no hypothesis)
#   OLH_maximin.lean      maximin_bound, two_distances_olh   (Proposition 6: distances between runs)
#   OLH_symbol.lean, OLH_witt.lean, OLH_hasse_main.lean, OLH_hilbert.lean, OLH_theorem2.lean,
#   OLH_corollary2.lean,  Theorem 2, Corollary 2, the upper bounds of Table 1 for odd run sizes, and
#   OLH_corollary1.lean   the first two statements of Corollary 1 through Theorem 2
#                         (with the five files of MathlibExt/, see MathlibExt/README.md)
#   OLH_circulant.lean,   Propositions 2 and 5 as general theorems (two and four circulant blocks
#   OLH_circulant4.lean   with a border)
#   OLH_lemma3.lean       Lemma 3 as a general theorem (no congruence obstruction)
#   OLH_lemma1_array.lean,  Lemma 1 as a general theorem (from q runs to q^d runs, q a prime power),
#   OLH_lemma1.lean       with the finite fields of Mathlib
#   OLH_tournament.lean,  Theorem 7: the lift from m to 4m runs (../OLH_h4.lean) applied to the blocks of a
#   OLH_paley.lean,       doubly regular tournament, the Paley tournaments and the arrays of Lemma 2 over a
#   OLH_signs.lean,       finite field, the columns of signs from Paley and Sylvester matrices, and the
#   OLH_rate.lean,        rate 1296 k^3, with no hypothesis; Corollary 4 with no hypothesis
#   OLH_corollary4.lean
#   OLH_maximin_converse.lean  the converse of Proposition 6 (b): a design that attains the distance
#                         bound has the classes of (b); no design with 52 runs and 48 columns attains it
#   OLH_rule_distance.lean  every design of the rule of Theorem 4 attains the distance bound
#   OLH_two_squares.lean  the statements that use the theorem on sums of two squares (remark after
#                         Theorem 1, Corollary 1 part 3, Corollary 2 part 4, the border equation)
#   OLH_small.lean        8 <= k*(11) <= 9 and 8 <= k*(12) <= 9
#   OLH_pow2.lean         powers of two: 2^(2^k + t) runs and 2^(2^k + t) - 2^(t+1) columns with no hypothesis;
#                         2^m - 2 columns exactly when m is a power of 2
#   OLH_pow2_distance.lean  every design of the rule with doubling steps (Theorem 3 (b)) attains the
#                         distance bound: 2^(t+1) classes of runs, two distances
#   OLH_couple.lean       the coupling of Lin, Mukerjee and Tang: an orthogonal array with s^2 rows and an orthogonal
#                         Latin hypercube with s runs and p columns give s^2 runs and 2pf columns
# and then prints the statements and axioms of these theorems to Check_theorem2.txt,
# Check_circulant.txt, Check_lemmas.txt, Check_rate.txt, Check_distance.txt, Check_two_squares.txt, Check_small.txt, Check_pow2.txt and Check_pow2_distance.txt.  run_examples.sh then checks that the designs of the paper are designs of
# Propositions 2 and 5.
# The twenty-four core-only files they import are copied here from the parent folder first.
# OLH_dist256.lean (the distances of the 256-run design) needs the files of ../r256: see run_256.sh.
#
# Downloads: the Lean toolchain manager elan (if missing), Lean 4.36.0, Mathlib and its prebuilt cache
# (about 6 GB on disk in this folder, ~/.elan and ~/.cache/mathlib).  Nothing else is changed.
# Time: about 10 minutes, most of it download and the kernel checks of OLH_many.lean.
set -e
cd "$(dirname "$0")"
for m in OLH OLH_nine OLH_sixteen OLH_upper OLH_many OLH_product OLH_stack OLH_oa OLH_cube OLH_growth \
         RuleSum RuleWeights RuleLatin RuleMain RulePrim RulePlus OLH_dist OLH_groups OLH_dprod OLH_h4 \
         OLH_law FourSq OLH_law_cases Border; do
  cp "../$m.lean" .
done
if ! command -v lake >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/lake" ]; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
lake update
lake exe cache get
lake build 2>&1 | tee build.log
lake env lean Check_theorem2.lean > Check_theorem2.txt
lake env lean Check_circulant.lean > Check_circulant.txt
lake env lean Check_lemmas.lean > Check_lemmas.txt
lake env lean Check_rate.lean > Check_rate.txt
lake env lean Check_distance.lean > Check_distance.txt
lake env lean Check_two_squares.lean > Check_two_squares.txt
lake env lean Check_small.lean > Check_small.txt
lake env lean Check_pow2.lean > Check_pow2.txt
lake env lean Check_pow2_distance.lean > Check_pow2_distance.txt
echo "--- the lines that matter ---"
grep -n "growth_odd_unconditional\|primData_exists\|rule_all\|maximin_bound\|two_distances_olh\|error" build.log || true
echo "--- Theorem 2 and Corollary 2: git diff Check_theorem2.txt shows whether your build prints what ours printed ---"
grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" Check_theorem2.txt
