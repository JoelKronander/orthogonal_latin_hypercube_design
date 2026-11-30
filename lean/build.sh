#!/bin/sh
# Compiles the Lean files of this folder in dependency order with plain `lean` (no lake, no Mathlib),
# then writes the statement and the axioms of every theorem that the paper names to lean_output/.
# `git diff lean_output` shows whether your build prints what ours printed.
#
# Needs Lean 4.36.0 on the PATH.  With elan installed, the file lean-toolchain selects it.
#
#   ./build.sh          everything except the 256-run design (about 30 minutes on one core)
#   ./build.sh all      everything; the 336 files of r256/ add about an hour and a half
#   ./build.sh clean    removes the compiled files
#
# One file at a time on purpose: some files need up to 3.6 GB of memory.
# A file is skipped when its .olean is newer than its source, so an interrupted build can be resumed.
set -e
cd "$(dirname "$0")"
export LEAN_PATH=.:fc:r16:r64:r256:dist
mode=${1:-quick}
if [ "$mode" = clean ]; then
  find . -name '*.olean' -delete -o -name '*.ilean' -delete
  exit 0
fi
while read -r f; do
  case "$mode:$f" in quick:r256/*) continue ;; esac
  o="${f%.lean}.olean"
  if [ ! -f "$o" ] || [ "$f" -nt "$o" ]; then
    echo "lean $f"
    lean --root="$(dirname "$f")" -o "$o" "$f"      # --root: the module is named after the file alone
  fi
done < build_order.txt
checks="Check_main Check_40 Check_growth Check_dist"
[ "$mode" = all ] && checks="$checks Check_256"
mkdir -p lean_output
for c in $checks; do
  echo "lean $c.lean"
  lean "$c.lean" > "lean_output/$c.txt"
done
echo "done: see lean_output/"
