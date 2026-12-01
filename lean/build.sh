#!/bin/sh
# Builds everything with lake and writes the statements and axioms of the paper's theorems to
# check_output.txt.  Needs elan (https://github.com/leanprover/elan); downloads Lean 4.36.0, Mathlib
# and its prebuilt cache (about 6 GB).  About ten minutes on two cores after the download.
set -e
cd "$(dirname "$0")"
lake exe cache get
lake build 2>&1 | tee build.log
lake env lean Check.lean > check_output.txt
git diff --stat check_output.txt
