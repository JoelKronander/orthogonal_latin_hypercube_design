#!/usr/bin/env bash
# run_ec2.sh -- run the search of sieve3.c for 52 runs on one machine so that it survives being stopped.
#
# Supports Google Cloud (GCP) Spot VMs, AWS EC2 Spot Instances, and any Linux machine (see RUN_52.md).
# Put this file and sieve3.c in one directory.
#
#   ./run_ec2.sh build      compile sieve3.c for 52 runs
#   ./run_ec2.sh bench      two minutes of the search: classes per hour, and the hours per expected solution
#   ./run_ec2.sh run        the search; it continues where it was, and stops cleanly on a signal or on a
#                           GCP / AWS Spot preemption notice
#   ./run_ec2.sh install    make "run" a service that starts at every boot (uses sudo and systemd)
#   ./run_ec2.sh status     where the search stands
#
# Settings: environment variables, or a file run_ec2.conf next to this script with lines NAME=value.
#   THREADS       threads (default: all processors)
#   FIRST, COUNT  the classes FIRST .. FIRST+COUNT-1 (default: from 0, no end); give every machine its own range
#   STOP_AFTER    stop after this many solutions (default 1; 0: never)
#   BUDGET_HOURS  stop after this many hours of searching, counted over all restarts (default 0: no limit)
#   ON_DONE       a command run once when the search ends (solution found, classes done or budget used),
#                 for example  ON_DONE="sudo shutdown -h now"  to stop paying for the machine
#   EFF           -e of sieve3: pass over the smaller classes (default 1.05; 0: take all)
# Files it writes, all in this directory: sieve52, patterns52.bin, state52.txt (the place to continue),
# search.log, solutions_n52.txt (one line per solution), seconds_used, DONE.
set -u
cd "$(dirname "$0")" || exit 1
[ -f run_ec2.conf ] && . ./run_ec2.conf

THREADS=${THREADS:-$(nproc)}
FIRST=${FIRST:-0}
COUNT=${COUNT:-}
STOP_AFTER=${STOP_AFTER:-1}
BUDGET_HOURS=${BUDGET_HOURS:-0}
ON_DONE=${ON_DONE:-}
EFF=${EFF:-1.05}
IMDS=${IMDS:-http://169.254.169.254}
GCP_MD=${GCP_MD:-http://metadata.google.internal}
NOTICE_SLEEP=${NOTICE_SLEEP:-600}       # after an interruption notice: wait for the machine to be stopped
BENCH_SEC=${BENCH_SEC:-120}

# the search: border, the values of a, the class modulo 3 (see the header of sieve3.c and RUN_52.md)
SEARCH="-B 11,41 -A 3,21,39,15,33,51,13,31,49,5,23,43 -d 15932 -P patterns52.bin"
# classes per expected solution for this search, in the Gaussian model, and 2.2 times that (the factor seen
# at 40 runs)
CLASSES_MODEL=18600000
CLASSES_HIGH=40900000

say() { echo "$(date '+%Y-%m-%d %H:%M:%S') $*" | tee -a search.log; }

cmd_build() {
    if ! command -v cc >/dev/null 2>&1; then
        echo "no C compiler; trying to install gcc"
        if command -v dnf >/dev/null 2>&1; then sudo dnf install -y gcc
        elif command -v apt-get >/dev/null 2>&1; then sudo apt-get update && sudo apt-get install -y gcc
        else echo "install a C compiler and run this again"; exit 1; fi
    fi
    cc -O3 -march=native -DN=52 -o sieve52 sieve3.c -lpthread -lm || { echo "the compilation failed"; exit 1; }
    echo "built ./sieve52"
}
need_build() { [ -x sieve52 ] && [ sieve52 -nt sieve3.c ] || cmd_build; }

cmd_bench() {
    need_build
    echo "running $THREADS threads for $BENCH_SEC seconds (the first run also lists the patterns, about 2 core-minutes)"
    ./sieve52 -t "$THREADS" $SEARCH -e "$EFF" -c 5000000000 -n 1000000000 -T "$BENCH_SEC" -q > bench.log 2>&1
    local line; line=$(grep '^finished:' bench.log)
    [ -n "$line" ] || { echo "no result; see bench.log"; tail -5 bench.log; exit 1; }
    echo "$line" | awk -v t="$THREADS" -v m="$CLASSES_MODEL" -v h="$CLASSES_HIGH" '{
        n = $2; s = 0; for (i = 1; i < NF; i++) if ($i == "in") { s = $(i + 1); gsub(/[^0-9]/, "", s); break }
        if (s <= 0) { print "the run was too short"; exit 1 }
        r = n / s * 3600
        printf "%d classes in %d s with %d threads: %.0f classes per hour, %.2f core-seconds per class\n", n, s, t, r, s * t / n
        printf "hours per expected solution on this machine: %.0f (model) to %.0f (2.2 times the model)\n", m / r, h / r
        printf "one expected solution of searching finds a design with probability 63%%, two with 86%%\n" }'
}

gcp_spot_notice() {     # 0 if GCP Compute Engine has marked this Spot VM as preempted (~30 s notice)
    local val
    val=$(curl -sf -m 2 -H "Metadata-Flavor: Google" "$GCP_MD/computeMetadata/v1/instance/preempted" 2>/dev/null) || return 1
    [ "$val" = "TRUE" ]
}
aws_spot_notice() {     # 0 if AWS EC2 has announced that it will stop or terminate this instance (~2 min notice)
    local tok code
    tok=$(curl -s -m 2 -X PUT "$IMDS/latest/api/token" -H "X-aws-ec2-metadata-token-ttl-seconds: 60" 2>/dev/null) || return 1
    code=$(curl -s -m 2 -o /dev/null -w '%{http_code}' -H "X-aws-ec2-metadata-token: $tok" "$IMDS/latest/meta-data/spot/instance-action" 2>/dev/null)
    [ "$code" = 200 ]
}
watch_spot() {          # $1: the process to stop when a GCP or AWS Spot notice arrives
    local cloud="" interval=5
    if curl -sf -m 2 -o /dev/null -H "Metadata-Flavor: Google" "$GCP_MD/computeMetadata/v1/instance/preempted" 2>/dev/null; then
        cloud=gcp; interval=2
    elif curl -sf -m 2 -o /dev/null -X PUT "$IMDS/latest/api/token" -H "X-aws-ec2-metadata-token-ttl-seconds: 60" 2>/dev/null; then
        cloud=aws; interval=5
    else
        return 0        # not on GCP or AWS
    fi
    while kill -0 "$1" 2>/dev/null; do
        if { [ "$cloud" = gcp ] && gcp_spot_notice; } || { [ "$cloud" = aws ] && aws_spot_notice; }; then
            date > spot_notice
            say "Spot interruption notice ($cloud): stopping the search cleanly"
            kill -TERM "$1" 2>/dev/null
            return 0
        fi
        sleep "$interval"
    done
}
finish() {              # $1: why
    say "the search has ended: $1"
    echo "$1" > DONE
    if [ -n "$ON_DONE" ]; then say "running: $ON_DONE"; sh -c "$ON_DONE"; fi
    exit 0
}

cmd_run() {
    if [ -f DONE ]; then echo "the search has ended ($(cat DONE)); remove the file DONE to run again"; exit 0; fi
    need_build
    rm -f spot_notice
    local used tflag="" nflag="" pid rc start
    used=$(cat seconds_used 2>/dev/null || echo 0)
    if [ "$BUDGET_HOURS" != 0 ]; then
        local left; left=$(awk -v b="$BUDGET_HOURS" -v u="$used" 'BEGIN { printf "%d", b * 3600 - u }')
        [ "$left" -gt 0 ] || finish "the budget of $BUDGET_HOURS hours is used"
        tflag="-T $left"
    fi
    [ -n "$COUNT" ] && nflag="-n $COUNT"
    say "starting: $THREADS threads, first class $FIRST${COUNT:+, $COUNT classes}, $used seconds used so far"
    ./sieve52 -t "$THREADS" $SEARCH -e "$EFF" -R state52.txt -x "$STOP_AFTER" -c "$FIRST" $nflag $tflag -q >> search.log 2>&1 &
    pid=$!
    trap 'kill -TERM $pid 2>/dev/null' TERM INT HUP
    watch_spot "$pid" &
    start=$(date +%s)
    wait "$pid"; rc=$?                                          # a signal to this script ends the wait early:
    while kill -0 "$pid" 2>/dev/null; do wait "$pid"; rc=$?; done   # then wait again for the search to finish its classes
    echo $(( used + $(date +%s) - start )) > seconds_used
    if [ -s solutions_n52.txt ]; then say "SOLUTIONS so far: $(wc -l < solutions_n52.txt) (solutions_n52.txt)"; fi
    case "$rc" in
        0)  if [ "$STOP_AFTER" != 0 ] && [ -s solutions_n52.txt ] && [ "$(wc -l < solutions_n52.txt)" -ge "$STOP_AFTER" ]; then finish "a solution was found"; else finish "all classes of the range are done"; fi ;;
        10) if [ -f spot_notice ]; then say "waiting for the machine to be stopped"; sleep "$NOTICE_SLEEP" & wait $!; exit 1; fi
            if [ -n "$tflag" ] && [ "$(awk -v b="$BUDGET_HOURS" -v u="$(cat seconds_used)" 'BEGIN { print (u >= b * 3600 - 5) }')" = 1 ]; then finish "the budget of $BUDGET_HOURS hours is used"; fi
            say "stopped by a signal; it continues at $(tail -1 state52.txt 2>/dev/null) when it is run again"; exit 1 ;;
        *)  say "sieve52 ended with status $rc; see search.log"; sleep 30; exit 1 ;;
    esac
}

cmd_install() {
    need_build
    local dir user; dir=$(pwd); user=$(id -un)
    sudo tee /etc/systemd/system/sieve52.service > /dev/null <<EOF
[Unit]
Description=Search for an orthogonal Latin hypercube with 52 runs (sieve3.c)
After=network-online.target

[Service]
Type=simple
User=$user
WorkingDirectory=$dir
ExecStart=$dir/run_ec2.sh run
Restart=on-failure
RestartSec=30
KillMode=mixed
KillSignal=SIGTERM
TimeoutStopSec=120

[Install]
WantedBy=multi-user.target
EOF
    sudo systemctl daemon-reload && sudo systemctl enable --now sieve52.service && echo "the service sieve52 is running; see ./run_ec2.sh status"
}

cmd_status() {
    [ -f DONE ] && echo "ended: $(cat DONE)"
    [ -f state52.txt ] && echo "place to continue: $(tail -1 state52.txt)"
    [ -f seconds_used ] && awk '{ printf "hours of searching so far: %.1f\n", $1 / 3600 }' seconds_used
    if [ -s solutions_n52.txt ]; then echo "SOLUTIONS: $(wc -l < solutions_n52.txt)"; cat solutions_n52.txt; else echo "no solution yet"; fi
    [ -f search.log ] && { echo "--- last lines of search.log"; tail -6 search.log; }
}

case "${1:-}" in
    build) cmd_build ;;
    bench) cmd_bench ;;
    run) cmd_run ;;
    install) cmd_install ;;
    status) cmd_status ;;
    *) sed -n '2,22p' "$0" | sed 's/^# \{0,1\}//'; exit 1 ;;
esac
