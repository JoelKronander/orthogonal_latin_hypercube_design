#!/usr/bin/env bash
# run_u13_worker.sh -- build, audit, benchmark, enumerate Stage 1, and run Stage 2 of olh13_9_check
# on a single Linux VM (GCP Spot or standard) with clean preemption checkpointing.
#
# Usage:
#   ./run_u13_worker.sh build
#   ./run_u13_worker.sh audit
#   ./run_u13_worker.sh bench [N_ORBITS]
#   ./run_u13_worker.sh stage1
#   ./run_u13_worker.sh run
#   ./run_u13_worker.sh install
#   ./run_u13_worker.sh status
#
# Config via env vars or ./run_u13.conf:
#   SHARD          shard index 0..NUM_SHARDS-1 (default: 0)
#   NUM_SHARDS     total shard count (default: 4)
#   THREADS        worker threads (default: nproc)
#   STOP_ON_FIND   1 to stop immediately on finding OLH(13,9), 0 to keep searching (default: 1)
#   ORBITS_BIN     path to Stage 1 binary table (default: u13_orbits.bin)
#   ON_DONE        shell command to run on completion (e.g. "sudo shutdown -h now")
set -u
cd "$(dirname "$0")" || exit 1
[ -f run_u13.conf ] && . ./run_u13.conf

SHARD=${SHARD:-0}
NUM_SHARDS=${NUM_SHARDS:-4}
THREADS=${THREADS:-$(nproc)}
STOP_ON_FIND=${STOP_ON_FIND:-1}
ORBITS_BIN=${ORBITS_BIN:-u13_orbits.bin}
ON_DONE=${ON_DONE:-}
GCP_MD=${GCP_MD:-http://metadata.google.internal}
NOTICE_SLEEP=${NOTICE_SLEEP:-600}

say() { echo "$(date '+%Y-%m-%d %H:%M:%S') $*" | tee -a search.log; }

cmd_build() {
    if ! command -v g++ >/dev/null 2>&1; then
        echo "Installing g++..."
        if command -v apt-get >/dev/null 2>&1; then
            sudo apt-get update -qq && sudo apt-get install -y -qq g++ curl
        elif command -v dnf >/dev/null 2>&1; then
            sudo dnf install -y gcc-c++ curl
        else
            echo "No g++ found and unsupported package manager" >&2
            exit 1
        fi
    fi
    g++ -O3 -march=native -std=c++17 -pthread olh13_9_check.cpp -o olh13_9_check || { echo "Build failed" >&2; exit 1; }
    echo "Built ./olh13_9_check"
}
need_build() { [ -x olh13_9_check ] && [ olh13_9_check -nt olh13_9_check.cpp ] || cmd_build; }

cmd_audit() {
    need_build
    ./olh13_9_check --audit
}

cmd_bench() {
    need_build
    local n="${1:-384}"
    ./olh13_9_check --bench "$n" --threads "$THREADS"
}

cmd_stage1() {
    need_build
    say "Starting Stage 1 orbit enumeration -> $ORBITS_BIN ($THREADS threads)"
    ./olh13_9_check --stage1 "$ORBITS_BIN" --threads "$THREADS" 2>&1 | tee -a stage1.log
    local rc=${PIPESTATUS[0]}
    if [ "$rc" -ne 0 ]; then
        say "Stage 1 failed with exit code $rc"
        exit "$rc"
    fi
    sha256sum "$ORBITS_BIN" | tee orbits_sha256.txt
    say "Stage 1 completed and checksummed."
}

gcp_spot_notice() {
    local val
    val=$(curl -sf -m 2 -H "Metadata-Flavor: Google" "$GCP_MD/computeMetadata/v1/instance/preempted" 2>/dev/null) || return 1
    [ "$val" = "TRUE" ]
}

watch_spot() {
    local pid="$1"
    if ! curl -sf -m 2 -o /dev/null -H "Metadata-Flavor: Google" "$GCP_MD/computeMetadata/v1/instance/preempted" 2>/dev/null; then
        return 0
    fi
    while kill -0 "$pid" 2>/dev/null; do
        if gcp_spot_notice; then
            date > spot_notice
            say "GCP Spot preemption notice received: sending SIGTERM to PID $pid"
            kill -TERM "$pid" 2>/dev/null
            return 0
        fi
        sleep 2
    done
}

finish() {
    local reason="$1"
    say "Shard $SHARD/$NUM_SHARDS ended: $reason"
    echo "$reason" > DONE
    if [ -n "$ON_DONE" ]; then
        say "Running ON_DONE: $ON_DONE"
        sh -c "$ON_DONE"
    fi
    exit 0
}

cmd_run() {
    if [ -f DONE ]; then
        echo "Already finished ($(cat DONE)). Remove DONE to re-run."
        exit 0
    fi
    if [ ! -f "$ORBITS_BIN" ]; then
        say "ERROR: $ORBITS_BIN not found!"
        exit 1
    fi
    need_build
    rm -f spot_notice
    local state_file="state_shard_${SHARD}.txt"
    local extra=()
    [ "$STOP_ON_FIND" = "1" ] && extra+=(--stop-on-find)

    say "Starting Stage 2 shard $SHARD/$NUM_SHARDS on $THREADS threads (state=$state_file, stop_on_find=$STOP_ON_FIND)"
    ./olh13_9_check --stage2 "$ORBITS_BIN" --shard "${SHARD}/${NUM_SHARDS}" --state "$state_file" --threads "$THREADS" "${extra[@]}" >> search.log 2>&1 &
    local pid=$!
    trap 'kill -TERM $pid 2>/dev/null' TERM INT HUP
    watch_spot "$pid" &
    local wpid=$!

    local rc=0
    wait "$pid"; rc=$?
    while kill -0 "$pid" 2>/dev/null; do wait "$pid"; rc=$?; done
    kill "$wpid" 2>/dev/null || true

    if [ -s FOUND_OLH13_9.txt ]; then
        say "JACKPOT: FOUND_OLH13_9.txt is non-empty!"
    fi

    case "$rc" in
        0)
            if [ -s FOUND_OLH13_9.txt ] && [ "$STOP_ON_FIND" = "1" ]; then
                finish "FOUND OLH(13, 9) in shard $SHARD/$NUM_SHARDS!"
            elif [ -f "DONE_shard_${SHARD}.txt" ]; then
                finish "shard $SHARD/$NUM_SHARDS complete (0 OLH(13,9) or full census)"
            else
                finish "exited 0"
            fi
            ;;
        10)
            if [ -f spot_notice ]; then
                say "Paused cleanly for GCP Spot preemption; waiting for host stop."
                sleep "$NOTICE_SLEEP" & wait $!
                exit 1
            fi
            say "Paused cleanly by signal; will resume from $state_file."
            exit 1
            ;;
        *)
            say "olh13_9_check exited unexpectedly with status $rc; check search.log"
            sleep 15
            exit 1
            ;;
    esac
}

cmd_install() {
    need_build
    local dir user
    dir=$(pwd)
    user=$(id -un)
    sudo tee /etc/systemd/system/olh13.service > /dev/null <<EOF
[Unit]
Description=Mass-certified OLH(13,9) Orthogonal Grassmannian Search (shard $SHARD/$NUM_SHARDS)
After=network-online.target

[Service]
Type=simple
User=$user
WorkingDirectory=$dir
ExecStart=$dir/run_u13_worker.sh run
Restart=on-failure
RestartSec=15
KillMode=mixed
KillSignal=SIGTERM
TimeoutStopSec=60

[Install]
WantedBy=multi-user.target
EOF
    sudo systemctl daemon-reload
    sudo systemctl enable olh13.service
    sudo systemctl restart olh13.service
    echo "Installed and started olh13.service (shard $SHARD/$NUM_SHARDS)"
}

cmd_status() {
    printf "service: "; systemctl is-active olh13.service 2>/dev/null || true
    [ -f DONE ] && echo "DONE: $(cat DONE)"
    [ -f "DONE_shard_${SHARD}.txt" ] && { echo "--- DONE_shard_${SHARD}.txt ---"; cat "DONE_shard_${SHARD}.txt"; }
    [ -s FOUND_OLH13_9.txt ] && echo "!!! FOUND_OLH13_9.txt PRESENT ($(wc -l < FOUND_OLH13_9.txt) lines) !!!"
    [ -f "state_shard_${SHARD}.txt" ] && { echo "--- state_shard_${SHARD}.txt ---"; tr '\n' ' ' < "state_shard_${SHARD}.txt"; echo ""; }
    [ -f search.log ] && { echo "--- tail search.log ---"; tail -n 4 search.log; }
}

case "${1:-}" in
    build)   cmd_build ;;
    audit)   cmd_audit ;;
    bench)   shift; cmd_bench "$@" ;;
    stage1)  cmd_stage1 ;;
    run)     cmd_run ;;
    install) cmd_install ;;
    status)  cmd_status ;;
    *) echo "Usage: $0 {build|audit|bench [N]|stage1|run|install|status}"; exit 1 ;;
esac
