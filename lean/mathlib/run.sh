#!/bin/sh
# Builds the Lean files that use Mathlib (tag v4.24.0):
#   OLH_dirichlet.lean   growth_odd_unconditional   (Theorem 6 with no hypothesis)
#   OLH_primitive.lean   rule_all, kstar_rule_all   (Theorem 4 for every m = 2^k, k >= 2, with no hypothesis)
#   OLH_maximin.lean     maximin_bound, two_distances_olh   (Proposition 6: distances between runs)
# The seventeen core-only files they import are copied here from the parent folder first.
# OLH_dist256.lean (the distances of the 256-run design) needs the files of ../r256: see run_256.sh.
#
# Downloads: the Lean toolchain manager elan (if missing), Lean 4.24.0, Mathlib and its prebuilt cache
# (about 6 GB on disk in this folder, ~/.elan and ~/.cache/mathlib).  Nothing else is changed.
# Time: about 10 minutes, most of it download and the kernel checks of OLH_many.lean.
set -e
cd "$(dirname "$0")"
for m in OLH OLH_nine OLH_sixteen OLH_upper OLH_many OLH_product OLH_stack OLH_oa OLH_cube OLH_growth \
         RuleSum RuleWeights RuleLatin RuleMain RulePrim OLH_dist OLH_groups; do
  cp "../$m.lean" .
done
if ! command -v lake >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/lake" ]; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
lake update
lake exe cache get
lake build 2>&1 | tee build.log
echo "--- the lines that matter ---"
grep -n "growth_odd_unconditional\|primData_exists\|rule_all\|maximin_bound\|two_distances_olh\|error" build.log || true
