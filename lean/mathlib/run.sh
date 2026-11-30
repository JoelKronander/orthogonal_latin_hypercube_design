#!/bin/sh
# Builds the Lean files that use Mathlib (tag v4.36.0) with lake.  Numbers are those of the paper.
#   OLH_symbol.lean, OLH_witt.lean, OLH_hasse_main.lean, OLH_hilbert.lean, OLH_theorem2.lean,
#   OLH_corollary2.lean   Proposition 5, Theorem 1 (b), and the upper bounds of Table 2 for the odd run
#                         sizes (with the five files of MathlibExt/, see MathlibExt/README.md)
#   OLH_corollary1.lean,  Theorem 1 (a) through Proposition 5: no design with n - 2 columns when a prime
#   OLH_theorem1a.lean    p = 3 (mod 4) divides 3(n^2 - 1) to an odd power; the equation x^2 + y^2 = 3(n^2 - 1)z^2
#   OLH_two_squares.lean  the statements that use the theorem on sums of two squares (the criterion in
#                         Theorem 1 (a), the remark for n = 12m + 4, the border equation)
#   OLH_small.lean        8 <= k*(11) <= 9 and 8 <= k*(12) <= 9
#   OLH_circulant.lean,   Propositions 1 and 2 as general theorems (two and four circulant blocks
#   OLH_circulant4.lean   with a border)
#   OLH_primitive.lean    rule_all, kstar_rule_all   (Theorem 3 (a) for every m = 2^k, k >= 2, with no hypothesis)
#   OLH_pow2.lean         Theorem 3 (b) and (c): 2^(2^k + t) runs and 2^(2^k + t) - 2^(t+1) columns with no
#                         hypothesis; 2^m - 2 columns exactly when m is a power of 2
#   OLH_dirichlet.lean,   Theorem 4 (a): growth_odd_unconditional, growth_all_unconditional
#   OLH_corollary4.lean
#   OLH_tournament.lean,  Theorem 4 (b) and (c): the lift from m to 4m runs (../OLH_h4.lean) applied to the blocks
#   OLH_paley.lean,       of a doubly regular tournament, the Paley tournaments and the arrays of Lemma 4 over a
#   OLH_signs.lean,       finite field, the columns of signs from Paley and Sylvester matrices, and the
#   OLH_rate.lean         rate 1296 k^3, with no hypothesis
#   OLH_multiples.lean    Lemma 2 with the designs of Theorem 2: 14 columns for every multiple of 16 and
#                         26 columns for every multiple of 28
#   OLH_couple.lean       the coupling of Lin, Mukerjee and Tang (Section 4.3): an orthogonal array with s^2
#                         rows and an orthogonal Latin hypercube with s runs and p columns give s^2 runs
#                         and 2pf columns
#   OLH_maximin.lean,     Theorem 5: maximin_bound, two_distances_olh, and the converse: a design that
#   OLH_maximin_converse.lean  attains the distance bound has the classes of the theorem; Corollary 1
#   OLH_rule_distance.lean,    every design of Theorem 3 attains the distance bound: two classes of runs
#   OLH_pow2_distance.lean     for (a), 2^(t+1) classes for (b)
# and then prints the statements and axioms of these theorems to Check_theorem2.txt, Check_circulant.txt,
# Check_rate.txt, Check_distance.txt, Check_two_squares.txt, Check_small.txt, Check_pow2.txt and
# Check_pow2_distance.txt.  run_examples.sh then checks that the designs of the paper are designs of
# Propositions 1 and 2, and compiles the seven designs of the coupling.
# The twenty-two core-only files they import are copied here from the parent folder first.
# OLH_dist256.lean (the distances of the 256-run design) needs the files of ../r256: see run_256.sh.
#
# Downloads: the Lean toolchain manager elan (if missing), Lean 4.36.0, Mathlib and its prebuilt cache
# (about 6 GB on disk in this folder, ~/.elan and ~/.cache/mathlib).  Nothing else is changed.
# Time: about 10 minutes, most of it download and the kernel checks of OLH_many.lean.
set -e
cd "$(dirname "$0")"
for m in OLH OLH_upper OLH_product OLH_stack OLH_many OLH_oa OLH_cube OLH_growth \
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
lake env lean Check_rate.lean > Check_rate.txt
lake env lean Check_distance.lean > Check_distance.txt
lake env lean Check_two_squares.lean > Check_two_squares.txt
lake env lean Check_small.lean > Check_small.txt
lake env lean Check_pow2.lean > Check_pow2.txt
lake env lean Check_pow2_distance.lean > Check_pow2_distance.txt
echo "--- the lines that matter ---"
grep -n "growth_odd_unconditional\|primData_exists\|rule_all\|maximin_bound\|two_distances_olh\|error" build.log || true
echo "--- Proposition 5 and Theorem 1 (b): git diff Check_theorem2.txt shows whether your build prints what ours printed ---"
grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" Check_theorem2.txt
