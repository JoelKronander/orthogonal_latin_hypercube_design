#!/bin/sh
# Compiles OLH_dist256.lean: every two runs of the design with 256 runs and 254 columns are at squared
# distance 11184640 or 11097260 (dist_256_254, dist_256_254_both).
# Run it after  ../build.sh all  (the compiled files of ../r256) and after  ./run.sh  (Mathlib and
# OLH_maximin.lean).  It uses plain `lean` with the search path of the lake project.
set -e
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
P=$(lake env printenv LEAN_PATH)
LEAN_PATH="$P:..:../fc:../r64:../r256" lean OLH_dist256.lean | tee build_256.log
