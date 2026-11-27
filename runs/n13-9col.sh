#!/bin/bash
# Random search for an OLH(13, 9) with ext2: one process per seed, each trying random pairs of
# base columns and looking for 7 more pairwise orthogonal columns.
# Stops every process as soon as one prints FOUND, or after LIMIT seconds of wall time.
#
# usage: n13-9col.sh EXT2 OUTDIR LIMIT_SECONDS SEED [SEED ...]
set -u
EXT2=$1; OUT=$2; LIMIT=$3; shift 3
mkdir -p "$OUT"
STATUS="$OUT/n13-9col.status"
start=$(date +%s)
echo "start $(date -u +%FT%TZ) seeds $* limit ${LIMIT}s" >> "$STATUS"
pids=(); logs=()
for seed in "$@"; do
  log="$OUT/n13-9col.seed$seed.log"
  "$EXT2" 13 2 7 100000 "$seed" > "$log" 2>&1 &
  pids+=($!); logs+=("$log")
done
reason="time limit"
while :; do
  sleep 10
  if grep -qs FOUND "${logs[@]}"; then reason="FOUND"; break; fi
  if [ $(( $(date +%s) - start )) -ge "$LIMIT" ]; then break; fi
  alive=0
  for p in "${pids[@]}"; do kill -0 "$p" 2>/dev/null && alive=1; done
  if [ "$alive" -eq 0 ]; then reason="all processes exited"; break; fi
done
kill "${pids[@]}" 2>/dev/null
wait 2>/dev/null
echo "end $(date -u +%FT%TZ) reason: $reason elapsed $(( $(date +%s) - start ))s" >> "$STATUS"
