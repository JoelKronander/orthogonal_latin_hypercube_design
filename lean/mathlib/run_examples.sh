#!/bin/sh
# Compiles the three files that show that the designs of the paper are designs of Propositions 2 and 5:
#   OLH_prop2_examples.lean   the eleven designs from two circulant blocks with 15 to 29 runs
#   OLH_prop2_40.lean         the four designs with 40 runs and 38 columns
#   OLH_prop5_examples.lean   the 29 designs from four circulant blocks
# Each design is shown to be equal to the design of the proposition for its sequences and border, and
# the conditions of the proposition are checked, so the proposition gives the design again.
# Run it after  ../build.sh  (the compiled design files of .. and ../fc) and after  ./run.sh  (Mathlib,
# OLH_circulant.lean and OLH_circulant4.lean).  It uses plain `lean` with the search path of the lake
# project, and writes what the files print to Check_examples.txt: 44 theorems with their axioms.
# Then it compiles OLH_couple_examples.lean (the coupling of OLH_couple.lean with the designs with 11 to 29 runs
# as base: 121 runs and 96 columns, ..., 841 runs and 780 columns) and writes the statements and axioms of
# OLH_couple.lean and of these seven designs to Check_couple.txt.
set -e
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
P=$(lake env printenv LEAN_PATH)
for f in OLH_prop2_examples OLH_prop2_40 OLH_prop5_examples; do
  echo "== $f.lean"
  LEAN_PATH="$P:..:../fc" lean "$f.lean"
done | tee Check_examples.txt
echo "== OLH_couple_examples.lean"
LEAN_PATH="$P:..:../fc" lean -o OLH_couple_examples.olean OLH_couple_examples.lean
LEAN_PATH="$P:.:..:../fc" lean Check_couple.lean > Check_couple.txt
cat Check_couple.txt
