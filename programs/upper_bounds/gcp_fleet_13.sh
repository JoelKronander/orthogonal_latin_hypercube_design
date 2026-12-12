#!/usr/bin/env bash
# gcp_fleet_13.sh -- manage the 4-VM GCP Spot fleet (384 vCPUs Intel Ice Lake AVX-512)
# for the mass-certified OLH(13, 9) search settling k*(13) in {8, 9}.
#
# Usage:
#   ./gcp_fleet_13.sh create [vm]    create all 4 VMs (or a single named VM, e.g. olh13-1)
#   ./gcp_fleet_13.sh upload [vm]    upload olh13_9_check.cpp + run_u13_worker.sh and build+audit
#   ./gcp_fleet_13.sh start          configure run_u13.conf and install+start systemd shard services
#   ./gcp_fleet_13.sh status         check VM states, shard progress, FOUND_OLH13_9.txt, DONE_shard_*
#   ./gcp_fleet_13.sh resume         restart any Spot-preempted VM (skips DONE/manual stops)
#   ./gcp_fleet_13.sh fetch          fetch all state/DONE/FOUND/log files into ./olh13_results/
#   ./gcp_fleet_13.sh delete [--yes] delete all 4 VMs and boot disks immediately
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
cd "$SCRIPT_DIR"

if [ -n "${GCLOUD:-}" ]; then
    :
elif command -v gcloud >/dev/null 2>&1; then
    GCLOUD=$(command -v gcloud)
elif [ -x /opt/homebrew/share/google-cloud-sdk/bin/gcloud ]; then
    GCLOUD=/opt/homebrew/share/google-cloud-sdk/bin/gcloud
else
    echo "gcloud not found" >&2
    exit 1
fi

PROJECT=${PROJECT:-latin-hyper-cube}
MACHINE_TYPE=${MACHINE_TYPE:-n2-highcpu-96}
MIN_CPU_PLATFORM=${MIN_CPU_PLATFORM-"Intel Ice Lake"}
PROVISIONING=${PROVISIONING:-SPOT}
BOOT_DISK_SIZE=${BOOT_DISK_SIZE:-20GB}
IMAGE_FAMILY=${IMAGE_FAMILY:-debian-12}
IMAGE_PROJECT=${IMAGE_PROJECT:-debian-cloud}
NUM_SHARDS=${NUM_SHARDS:-4}
STOP_ON_FIND=${STOP_ON_FIND:-1}
THREADS=${THREADS:-96}
FLEET=${FLEET:-"olh13-1:us-central1-a:0 olh13-2:us-central1-b:1 olh13-3:us-east1-d:2 olh13-4:us-east1-c:3"}

vm_state() {
    local vm=$1 zone=$2
    "$GCLOUD" compute instances describe "$vm" \
        --project="$PROJECT" --zone="$zone" \
        --format="value(status)" 2>/dev/null || echo "ABSENT"
}

cmd_create() {
    local only="${1:-}"
    local entry vm zone shard state
    for entry in $FLEET; do
        IFS=: read -r vm zone shard <<< "$entry"
        [ -n "$only" ] && [ "$vm" != "$only" ] && continue
        state=$(vm_state "$vm" "$zone")
        if [ "$state" != "ABSENT" ]; then
            echo "$vm ($zone, shard $shard/$NUM_SHARDS): already exists ($state)"
            continue
        fi
        echo "Creating $vm ($zone, $MACHINE_TYPE, $PROVISIONING, shard $shard/$NUM_SHARDS)..."
        local args=(
            compute instances create "$vm"
            --project="$PROJECT"
            --zone="$zone"
            --machine-type="$MACHINE_TYPE"
            --image-family="$IMAGE_FAMILY"
            --image-project="$IMAGE_PROJECT"
            --boot-disk-size="$BOOT_DISK_SIZE"
            --scopes=storage-rw
        )
        if [ -n "$MIN_CPU_PLATFORM" ]; then
            args+=(--min-cpu-platform="$MIN_CPU_PLATFORM")
        fi
        if [ "$PROVISIONING" = "SPOT" ]; then
            args+=(--provisioning-model=SPOT --instance-termination-action=STOP)
        fi
        "$GCLOUD" "${args[@]}"
    done
}

cmd_upload() {
    local only="${1:-}"
    local entry vm zone shard
    for entry in $FLEET; do
        IFS=: read -r vm zone shard <<< "$entry"
        [ -n "$only" ] && [ "$vm" != "$only" ] && continue
        echo "=== Uploading & building on $vm ($zone) ==="
        "$GCLOUD" compute scp --quiet --project="$PROJECT" --zone="$zone" \
            "$SCRIPT_DIR/olh13_9_check.cpp" "$SCRIPT_DIR/run_u13_worker.sh" "$vm":~/
        "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" --command="
            chmod +x ~/run_u13_worker.sh
            ~/run_u13_worker.sh build
            ~/run_u13_worker.sh audit
        "
    done
}

cmd_start() {
    local entry vm zone shard
    for entry in $FLEET; do
        IFS=: read -r vm zone shard <<< "$entry"
        echo "=== Starting shard $shard/$NUM_SHARDS on $vm ($zone) ==="
        "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" --command="
            cat > ~/run_u13.conf <<'CONF'
SHARD=$shard
NUM_SHARDS=$NUM_SHARDS
THREADS=$THREADS
STOP_ON_FIND=$STOP_ON_FIND
ON_DONE=\"sudo shutdown -h now\"
CONF
            ~/run_u13_worker.sh install
        "
    done
}

cmd_status() {
    local entry vm zone shard state
    for entry in $FLEET; do
        IFS=: read -r vm zone shard <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        echo "=== $vm ($zone, shard $shard/$NUM_SHARDS) : $state ==="
        if [ "$state" = "RUNNING" ]; then
            "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" \
                --command="~/run_u13_worker.sh status" || true
        fi
    done
}

cmd_resume() {
    local entry vm zone shard state last_op
    for entry in $FLEET; do
        IFS=: read -r vm zone shard <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        if [ "$state" = "RUNNING" ]; then
            echo "$vm ($zone): RUNNING"
            continue
        fi
        if [ "$state" != "TERMINATED" ]; then
            echo "$vm ($zone): $state (skipping)"
            continue
        fi
        last_op=$("$GCLOUD" compute operations list \
            --project="$PROJECT" --zones="$zone" \
            --filter="targetLink~/${vm}\$" \
            --sort-by="~insertTime" --limit=1 \
            --format="value(operationType)" 2>/dev/null || true)
        if [ "$last_op" = "compute.instances.preempted" ]; then
            echo "$vm ($zone): preempted by GCP -- restarting to resume from state_shard_${shard}.txt"
            "$GCLOUD" compute instances start "$vm" --project="$PROJECT" --zone="$zone"
        else
            echo "$vm ($zone): TERMINATED (last op: ${last_op:-unknown}; likely DONE or manual stop)"
        fi
    done
}

cmd_fetch() {
    local out="$SCRIPT_DIR/olh13_results"
    mkdir -p "$out"
    local entry vm zone shard state
    for entry in $FLEET; do
        IFS=: read -r vm zone shard <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        if [ "$state" != "RUNNING" ]; then
            echo "$vm ($zone): skipped ($state)"
            continue
        fi
        mkdir -p "$out/$vm"
        echo "Fetching results from $vm ($zone) -> $out/$vm/"
        "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" \
            --command="ls -1 ~/DONE ~/DONE_shard_*.txt ~/state_shard_*.txt ~/FOUND_OLH13_9.txt ~/orbits_sha256.txt ~/search.log 2>/dev/null || true" | \
        while IFS= read -r f; do
            [ -n "$f" ] || continue
            "$GCLOUD" compute scp --quiet --project="$PROJECT" --zone="$zone" "$vm:$f" "$out/$vm/"
        done
    done
}

cmd_delete() {
    if [ "${1:-}" != "--yes" ] && [ "${1:-}" != "-y" ]; then
        echo "This will permanently delete all VMs and disks in FLEET ($PROJECT):"
        echo "  $FLEET"
        printf "Proceed? [y/N] "
        read -r ans
        [ "$ans" = "y" ] || [ "$ans" = "Y" ] || { echo "Aborted."; exit 0; }
    fi
    local entry vm zone shard state
    for entry in $FLEET; do
        IFS=: read -r vm zone shard <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        if [ "$state" = "ABSENT" ]; then
            echo "$vm ($zone): already absent"
            continue
        fi
        echo "Deleting $vm ($zone)..."
        "$GCLOUD" compute instances delete "$vm" --project="$PROJECT" --zone="$zone" --quiet
    done
}

case "${1:-}" in
    create) shift; cmd_create "$@" ;;
    upload) shift; cmd_upload "$@" ;;
    start)  cmd_start ;;
    status) cmd_status ;;
    resume) cmd_resume ;;
    fetch)  cmd_fetch ;;
    delete) shift; cmd_delete "$@" ;;
    *) sed -n '2,12p' "$0" | sed 's/^# \{0,1\}//'; exit 1 ;;
esac
