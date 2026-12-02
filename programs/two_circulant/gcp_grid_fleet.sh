#!/usr/bin/env bash
# gcp_grid_fleet.sh -- create, deploy, monitor, fetch, and delete a GCP Spot VM fleet
# running a hybrid portfolio of gauss_rrr.c (Elser's RRR) and grid_pt.c (O(h) Parallel Tempering)
# to find 52-run, 50-column Grid Designs (Section 4.1).
#
#   ./gcp_grid_fleet.sh create          create all VMs in FLEET
#   ./gcp_grid_fleet.sh deploy          upload solvers, compile with -O3 -march=native, start systemd service
#   ./gcp_grid_fleet.sh status          show VM state, rate, best residual, and solutions found
#   ./gcp_grid_fleet.sh fetch           copy solutions_grid52.txt and grid52.log into ./gcp_grid_results/
#   ./gcp_grid_fleet.sh delete [--yes]  delete all VMs (and their boot disks) to stop all charges
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "$0")" && pwd)
cd "$SCRIPT_DIR"
[ -f gcp_grid_fleet.conf ] && . ./gcp_grid_fleet.conf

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
MAX_SECS=${MAX_SECS:-14400}
STOP_AFTER=${STOP_AFTER:-1}

# FLEET entries: name:zone:u:r:solver(rrr|l1|l2):R:Tmin:Tmax:seed
# Hybrid 384-vCPU portfolio: 192 vCPUs gauss_rrr (both borders) + 192 vCPUs SIMD grid_pt L2 (calibrated T=[110,205])
FLEET=${FLEET:-"grid52-1:us-central1-a:11:41:rrr:0:0:0:1001 grid52-2:us-central1-b:11:41:l2:4:110:205:2102 grid52-3:us-east1-d:29:31:rrr:0:0:0:3003 grid52-4:us-east1-c:29:31:l2:1:115:195:4104"}

need_project() {
    if [ -z "$PROJECT" ] || [ "$PROJECT" = "(unset)" ]; then
        echo "No GCP project set. Run: gcloud config set project <id>" >&2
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
    local entry vm zone u r solver rep tmin tmax seed state
    for entry in $FLEET; do
        IFS=: read -r vm zone u r solver rep tmin tmax seed <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        if [ "$state" != "ABSENT" ]; then
            echo "$vm ($zone): already exists ($state)"
            continue
        fi
        echo "Creating $vm ($zone, $MACHINE_TYPE, $PROVISIONING, border=($u,$r) solver=$solver)..."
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

deploy_one() {
    local vm=$1 zone=$2 u=$3 r=$4 solver=$5 rep=$6 tmin=$7 tmax=$8 seed=$9
    echo "=== Deploying $vm ($zone, border=($u,$r), solver=$solver, R=$rep, T=[$tmin,$tmax], seed=$seed) ==="
    "$GCLOUD" compute scp --quiet --project="$PROJECT" --zone="$zone" \
        "$SCRIPT_DIR/grid_pt.c" "$SCRIPT_DIR/gauss_rrr.c" "$vm":~/
    "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" --command="
        set -euo pipefail
        if ! command -v gcc >/dev/null 2>&1; then
            sudo apt-get update -qq && sudo apt-get install -y -qq gcc
        fi
        gcc -O3 -march=native -Wall -Wextra -o ~/grid_pt ~/grid_pt.c -lpthread -lm
        gcc -O3 -march=native -ffast-math -Wall -Wextra -o ~/gauss_rrr ~/gauss_rrr.c -lpthread -lm
        NCORES=\$(nproc)
        if [ '$solver' = 'rrr' ]; then
            cat > ~/run_grid52.sh <<EOF
#!/usr/bin/env bash
set -euo pipefail
cd \"\$HOME\"
./gauss_rrr -n 52 -u $u -r $r -t \$NCORES -T $MAX_SECS -s $seed -o solutions_grid52.txt >> grid52.log 2>&1 || true
if [ -s solutions_grid52.txt ]; then
    touch DONE
fi
EOF
        else
            cat > ~/run_grid52.sh <<EOF
#!/usr/bin/env bash
set -euo pipefail
cd \"\$HOME\"
./grid_pt 52 $u $r -t \$NCORES -s $MAX_SECS -R $rep -m $solver -a $tmin -b $tmax -S $seed -k $STOP_AFTER -l 60 -o solutions_grid52.txt >> grid52.log 2>&1 || true
if [ -s solutions_grid52.txt ]; then
    touch DONE
fi
EOF
        fi
        chmod +x ~/run_grid52.sh
        sudo tee /etc/systemd/system/grid52.service >/dev/null <<EOF
[Unit]
Description=OLH(52,50) Grid Design Search ($solver)
After=network.target

[Service]
Type=simple
User=\$USER
WorkingDirectory=\$HOME
ExecStart=\$HOME/run_grid52.sh
Restart=no

[Install]
WantedBy=multi-user.target
EOF
        sudo systemctl daemon-reload
        sudo systemctl enable grid52.service
        sudo systemctl restart grid52.service
        echo \"Started grid52.service ($solver) on \$NCORES vCPUs\"
    "
}

cmd_deploy() {
    need_project
    local filter=${1:-}
    local entry vm zone u r solver rep tmin tmax seed
    for entry in $FLEET; do
        IFS=: read -r vm zone u r solver rep tmin tmax seed <<< "$entry"
        if [ -n "$filter" ] && [ "$vm" != "$filter" ]; then continue; fi
        deploy_one "$vm" "$zone" "$u" "$r" "$solver" "$rep" "$tmin" "$tmax" "$seed"
    done
}

cmd_status() {
    need_project
    local entry vm zone u r solver rep tmin tmax seed state
    for entry in $FLEET; do
        IFS=: read -r vm zone u r solver rep tmin tmax seed <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        echo "=== $vm ($zone, ($u,$r) $solver) : $state ==="
        if [ "$state" = "RUNNING" ]; then
            "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" --command="
                printf 'service: '; systemctl is-active grid52 || true
                if [ -s ~/solutions_grid52.txt ]; then
                    echo 'SOLUTIONS FOUND:'
                    cat ~/solutions_grid52.txt
                fi
                tail -n 3 ~/grid52.log 2>/dev/null || true
            " || true
        fi
    done
}

cmd_fetch() {
    need_project
    local out="$SCRIPT_DIR/gcp_grid_results"
    mkdir -p "$out"
    local entry vm zone u r solver rep tmin tmax seed state
    for entry in $FLEET; do
        IFS=: read -r vm zone u r solver rep tmin tmax seed <<< "$entry"
        state=$(vm_state "$vm" "$zone")
        if [ "$state" != "RUNNING" ]; then
            echo "$vm ($zone): skipped ($state)"
            continue
        fi
        mkdir -p "$out/$vm"
        "$GCLOUD" compute ssh --quiet --project="$PROJECT" --zone="$zone" "$vm" \
            --command="ls -1 ~/solutions_grid52.txt ~/grid52.log ~/DONE 2>/dev/null || true" | \
        while IFS= read -r f; do
            [ -n "$f" ] || continue
            "$GCLOUD" compute scp --quiet --project="$PROJECT" --zone="$zone" "$vm:$f" "$out/$vm/"
        done
    done
}

cmd_delete() {
    need_project
    local force=${1:-}
    if [ "$force" != "--yes" ]; then
        echo "About to DELETE all VMs in FLEET:"
        for entry in $FLEET; do
            IFS=: read -r vm zone _ <<< "$entry"
            echo "  $vm ($zone)"
        done
        read -r -p "Type DELETE to confirm: " ans
        [ "$ans" = "DELETE" ] || { echo "Aborted."; exit 1; }
    fi
    local entry vm zone state
    for entry in $FLEET; do
        IFS=: read -r vm zone _ <<< "$entry"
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
    deploy) cmd_deploy "${2:-}" ;;
    status) cmd_status ;;
    fetch)  cmd_fetch ;;
    delete) cmd_delete "${2:-}" ;;
    *)
        echo "Usage: $0 {create|deploy [vm]|status|fetch|delete [--yes]}" >&2
        exit 1
        ;;
esac
