#!/usr/bin/env bash
# gcp_fleet.sh -- create, deploy, monitor, resume, and clean up a GCP fleet running sieve3.c for 52 runs.
#
# Run from your local machine after `gcloud init`.  Keep this file next to sieve3.c and run_ec2.sh.
#
#   ./gcp_fleet.sh create          create all VMs in FLEET (skips any that already exist)
#   ./gcp_fleet.sh deploy          upload sieve3.c & run_ec2.sh, write run_ec2.conf, build & start service
#   ./gcp_fleet.sh update          atomically push an updated run_ec2.sh to running VMs without stopping search
#   ./gcp_fleet.sh status          show GCP VM status and ./run_ec2.sh status on every running VM
#   ./gcp_fleet.sh resume          restart any TERMINATED Spot VM whose last event was preemption (not DONE)
#   ./gcp_fleet.sh fetch           copy solutions_n52.txt, state52.txt, and seconds_used into ./gcp_results/
#   ./gcp_fleet.sh delete [--yes]  delete all VMs (and their boot disks) to stop all charges
#
# Configuration via environment variables or a local file gcp_fleet.conf next to this script:
#   PROJECT           GCP project ID (default: active gcloud project)
#   MACHINE_TYPE      Compute Engine machine type (default: n2-highcpu-96)
#   MIN_CPU_PLATFORM  minimum CPU platform (default: "Intel Ice Lake"; empty to omit)
#   PROVISIONING      SPOT or STANDARD (default: SPOT)
#   BOOT_DISK_SIZE    boot disk size (default: 20GB)
#   BUDGET_HOURS      per-VM search hour cap written to run_ec2.conf (default: 75)
#   STOP_AFTER        stop each VM after this many solutions (default: 1)
#   EFF               -e threshold passed to sieve52 (default: 1.05)
#   FLEET             space-separated entries of name:zone:first_class
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
cd "$SCRIPT_DIR"
[ -f gcp_fleet.conf ] && . ./gcp_fleet.conf

if [ -n "${GCLOUD:-}" ]; then
    :
elif command -v gcloud >/dev/null 2>&1; then
    GCLOUD=$(command -v gcloud)
elif [ -x /opt/homebrew/share/google-cloud-sdk/bin/gcloud ]; then
    GCLOUD=/opt/homebrew/share/google-cloud-sdk/bin/gcloud
else
    echo "gcloud not found; install Google Cloud CLI and run 'gcloud init'" >&2
    exit 1
fi

PROJECT=${PROJECT:-$("$GCLOUD" config get-value project 2>/dev/null || true)}
MACHINE_TYPE=${MACHINE_TYPE:-n2-highcpu-96}
MIN_CPU_PLATFORM=${MIN_CPU_PLATFORM-"Intel Ice Lake"}
PROVISIONING=${PROVISIONING:-SPOT}
BOOT_DISK_SIZE=${BOOT_DISK_SIZE:-20GB}
IMAGE_FAMILY=${IMAGE_FAMILY:-debian-12}
IMAGE_PROJECT=${IMAGE_PROJECT:-debian-cloud}
BUDGET_HOURS=${BUDGET_HOURS:-75}
STOP_AFTER=${STOP_AFTER:-1}
EFF=${EFF:-1.05}
FLEET=${FLEET:-"sieve52-1:us-central1-a:0 sieve52-2:us-central1-b:1000000000 sieve52-3:us-east1-d:2000000000 sieve52-4:us-east1-c:3000000000"}

need_project() {
    if [ -z "$PROJECT" ] || [ "$PROJECT" = "(unset)" ]; then
        echo "No GCP project set. Set PROJECT=<id> or run: gcloud config set project <id>" >&2
        exit 1
    fi
}

vm_state() {
    local vm=$1 zone=$2
    "$GCLOUD" compute instances describe "$vm" \
        --project="$PROJECT" --zone="$zone" \
        --format="value(status)" 2>/dev/null || echo "ABSENT"
}

cmd_create() {
    need_project
    local entry vm zone first state
    for entry in $FLEET; do
        IFS=: read -r vm zone first <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        if [ "$state" != "ABSENT" ]; then
            echo "$vm ($zone): already exists ($state)"
            continue
        fi
        echo "Creating $vm ($zone, $MACHINE_TYPE, $PROVISIONING)..."
        local args=(
            compute instances create "$vm"
            --project="$PROJECT"
            --zone="$zone"
            --machine-type="$MACHINE_TYPE"
            --image-family="$IMAGE_FAMILY"
            --image-project="$IMAGE_PROJECT"
            --boot-disk-size="$BOOT_DISK_SIZE"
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

cmd_deploy() {
    need_project
    local entry vm zone first
    for entry in $FLEET; do
        IFS=: read -r vm zone first <<< "$entry"
        echo "=== Deploying $vm ($zone, FIRST=$first, BUDGET_HOURS=$BUDGET_HOURS) ==="
        "$GCLOUD" compute scp --quiet --project="$PROJECT" --zone="$zone" \
            "$SCRIPT_DIR/sieve3.c" "$SCRIPT_DIR/run_ec2.sh" "$vm":~/
        "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" --command="
            chmod +x ~/run_ec2.sh
            cat > ~/run_ec2.conf <<'CONF'
FIRST=$first
BUDGET_HOURS=$BUDGET_HOURS
STOP_AFTER=$STOP_AFTER
EFF=$EFF
ON_DONE=\"sudo shutdown -h now\"
CONF
            ~/run_ec2.sh install
        "
    done
}

cmd_update() {
    need_project
    local entry vm zone first state
    for entry in $FLEET; do
        IFS=: read -r vm zone first <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        if [ "$state" != "RUNNING" ]; then
            echo "$vm ($zone): skipped ($state)"
            continue
        fi
        echo "Updating run_ec2.sh on $vm ($zone)..."
        "$GCLOUD" compute scp --quiet --project="$PROJECT" --zone="$zone" \
            "$SCRIPT_DIR/run_ec2.sh" "$vm":~/run_ec2.sh.new
        "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" \
            --command="chmod +x ~/run_ec2.sh.new && mv -f ~/run_ec2.sh.new ~/run_ec2.sh"
    done
}

cmd_status() {
    need_project
    local entry vm zone first state
    for entry in $FLEET; do
        IFS=: read -r vm zone first <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        echo "=== $vm ($zone, FIRST=$first) : $state ==="
        if [ "$state" = "RUNNING" ]; then
            "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" \
                --command="printf 'service: '; systemctl is-active sieve52 || true; ~/run_ec2.sh status" || true
        fi
    done
}

cmd_resume() {
    need_project
    local entry vm zone first state last_op
    for entry in $FLEET; do
        IFS=: read -r vm zone first <<< "$entry"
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
            echo "$vm ($zone): preempted by GCP -- starting back up to resume from state52.txt"
            "$GCLOUD" compute instances start "$vm" --project="$PROJECT" --zone="$zone"
        else
            echo "$vm ($zone): TERMINATED (last operation: ${last_op:-unknown}; likely DONE or manual stop -- not restarting)"
            echo "  Start manually to inspect solutions_n52.txt / DONE: gcloud compute instances start $vm --project=$PROJECT --zone=$zone"
        fi
    done
}

cmd_fetch() {
    need_project
    local out="$SCRIPT_DIR/gcp_results"
    mkdir -p "$out"
    local entry vm zone first state
    for entry in $FLEET; do
        IFS=: read -r vm zone first <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        if [ "$state" != "RUNNING" ]; then
            echo "$vm ($zone): skipped ($state)"
            continue
        fi
        mkdir -p "$out/$vm"
        echo "Fetching state/solutions from $vm ($zone) -> $out/$vm/"
        "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" \
            --command="ls -1 ~/solutions_n52.txt ~/state52.txt ~/seconds_used ~/DONE 2>/dev/null || true" | \
        while IFS= read -r f; do
            [ -n "$f" ] || continue
            "$GCLOUD" compute scp --quiet --project="$PROJECT" --zone="$zone" "$vm:$f" "$out/$vm/"
        done
    done
}

cmd_delete() {
    need_project
    if [ "${1:-}" != "--yes" ] && [ "${1:-}" != "-y" ]; then
        echo "This will permanently delete all VMs and disks in FLEET ($PROJECT):"
        echo "  $FLEET"
        printf "Proceed? [y/N] "
        read -r ans
        [ "$ans" = "y" ] || [ "$ans" = "Y" ] || { echo "Aborted."; exit 0; }
    fi
    local entry vm zone first state
    for entry in $FLEET; do
        IFS=: read -r vm zone first <<< "$entry"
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
    create) cmd_create ;;
    deploy) cmd_deploy ;;
    update) cmd_update ;;
    status) cmd_status ;;
    resume) cmd_resume ;;
    fetch)  cmd_fetch ;;
    delete) shift; cmd_delete "$@" ;;
    *) sed -n '2,23p' "$0" | sed 's/^# \{0,1\}//'; exit 1 ;;
esac
