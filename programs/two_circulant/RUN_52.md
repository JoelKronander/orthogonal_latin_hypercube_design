# Running the search for 52 runs

`sieve3.c` searches for an orthogonal Latin hypercube with 52 runs and 50 columns (two circulant blocks of
order 25 with a border). The design `designs/olh52_50.txt` of Theorem 2 (a) was found with it on
1 December 2026; until then this was the smallest open case of Conjecture 1. The search
is exhaustive inside each class it takes, but which class holds a solution is not known in advance, so the
time to the first solution is a matter of chance. `run_ec2.sh` runs it so that it survives being stopped (on GCP
Spot VMs, AWS EC2 Spot Instances, or any Linux machine), and `gcp_fleet.sh` automates a multi-VM GCP Spot
run.

## What to expect

`sieve3.c` uses AVX-512BW and AVX2 intrinsics, so x86 CPUs with native 512-bit AVX-512 (Intel Ice Lake or
newer, AMD Zen 5 / EPYC Turin) give the best speed per dollar.

Measured benchmarks (`./run_ec2.sh bench`, 120 seconds, default `EFF=1.05`):

| Machine | CPU | Threads | Measured rate | Hours / expected solution (model – 2.2×) |
|---|---|---:|---:|---:|
| **GCP `n2-highcpu-96`** (1 VM) | Intel Xeon Ice Lake @ 2.60 GHz (48 cores / 96 vCPUs, AVX-512) | 96 | 141,395 cls/hr | 132 – 289 hr |
| **GCP `n2-highcpu-96`** (1 VM, no SMT) | Intel Xeon Ice Lake @ 2.60 GHz (48 cores) | 48 | 124,997 cls/hr | 149 – 327 hr |
| **GCP 4× `n2-highcpu-96`** (fleet) | 384 vCPUs across 4 VMs (192 physical cores) | 4 × 96 | ~580,000 cls/hr | **~32 – 71 hr** |
| **AWS `c8a.4xlarge`** | AMD EPYC 9R45 Zen 5 (16 physical cores, no SMT, AVX-512) | 16 | 69,144 cls/hr (0.83 core-s/cls) | 269 – 592 hr *(192-core `c8a.48xlarge`: ~22 – 49 hr)* |

In the Gaussian model one solution is expected in 1.86·10⁷ classes; at 40 runs the model was 2.2 times
too optimistic (on four solutions only), which would make it 4.09·10⁷ classes. After one "expected
solution" of searching the chance of a hit is 63%, after two 86% (median time to first hit is 0.69× the
mean). `./run_ec2.sh bench` measures the machine at hand and prints the hours for it.

## Replicating the experiment on Google Cloud (GCP) Spot VMs

This is the tested setup used to run 384 vCPUs across four `n2-highcpu-96` Intel Ice Lake Spot VMs
(two in `us-central1`, two in `us-east1`), staying inside GCP's default per-region `N2_CPUS = 200` quota.

### 1. Prerequisites and quotas

1. Install the Google Cloud CLI (`brew install --cask gcloud-cli` on macOS) and sign in:

       gcloud init
       gcloud config set project <YOUR_PROJECT_ID>

2. Enable the Compute Engine API on the project (or visit Compute Engine once in the Cloud Console).
3. In **IAM & Admin → Quotas & System Limits**, ensure **`CPUs (all regions)`** (`CPUS_ALL_REGIONS`) is
   at least **384** (for 4 × `n2-highcpu-96`; use 192 for 2 VMs, or 96 for 1 VM). Each region (`us-central1`,
   `us-east1`) typically already allows `N2_CPUS = 200`, so splitting 2 VMs per region requires no per-family
   quota increase.

### 2. Launch the 4-VM Spot fleet (automated)

From `programs/two_circulant/`:

```sh
# 1. Create 4 n2-highcpu-96 Intel Ice Lake Spot VMs across 4 zones
#    (uses --instance-termination-action=STOP so disk/state survives preemption)
./gcp_fleet.sh create

# 2. Upload sieve3.c & run_ec2.sh, write disjoint run_ec2.conf ranges
#    (FIRST=0, 1000000000, 2000000000, 3000000000; BUDGET_HOURS=75; STOP_AFTER=1),
#    compile sieve52 (-O3 -march=native), and enable/start sieve52.service
./gcp_fleet.sh deploy

# 3. Check VM states, active progress, and whether any solution was found
./gcp_fleet.sh status
```

All defaults can be overridden via environment variables or a `gcp_fleet.conf` file next to `gcp_fleet.sh`
(for example `PROJECT`, `BUDGET_HOURS=150`, `PROVISIONING=STANDARD` for On-Demand, or a custom `FLEET`
list if a zone is temporarily out of stock).

### 3. Handling GCP Spot preemptions

When GCP preempts a Spot VM:
- GCP marks `http://metadata.google.internal/computeMetadata/v1/instance/preempted` as `TRUE` and sends an
  ACPI shutdown (~30 seconds notice).
- `run_ec2.sh` polls that metadata endpoint every 2 seconds (and also traps `SIGTERM` from systemd), tells
  `sieve52` to finish its current class (~2 seconds), writes `state52.txt` and `seconds_used`, and exits
  cleanly. If the VM stops abruptly, at most the last 20 seconds of work are repeated.
- Because the VM was created with `--instance-termination-action=STOP`, its boot disk is kept, and
  `sieve52.service` automatically resumes from `state52.txt` when the VM starts again.
- Unlike AWS persistent Spot requests, GCP does **not** automatically restart a stopped Spot VM. Run

      ./gcp_fleet.sh resume

  periodically (or on a cron job) to restart any VM whose last GCP operation was
  `compute.instances.preempted`. VMs that shut themselves down after hitting `STOP_AFTER` or `BUDGET_HOURS`
  are **not** restarted, so you can inspect them safely.

### 4. Single-VM GCP commands (manual replication)

To test or benchmark a single VM manually without `gcp_fleet.sh`:

```sh
gcloud compute instances create sieve52-1 \
  --zone=us-central1-a \
  --machine-type=n2-highcpu-96 \
  --min-cpu-platform="Intel Ice Lake" \
  --provisioning-model=SPOT \
  --instance-termination-action=STOP \
  --image-family=debian-12 \
  --image-project=debian-cloud \
  --boot-disk-size=20GB

gcloud compute scp --zone=us-central1-a sieve3.c run_ec2.sh sieve52-1:~/
gcloud compute ssh --zone=us-central1-a sieve52-1 --command='chmod +x ~/run_ec2.sh && ~/run_ec2.sh build && ~/run_ec2.sh bench'
```

### 5. Collecting a solution and cleaning up

1. Pull `solutions_n52.txt` and `state52.txt` from all running VMs into `./gcp_results/`:

       ./gcp_fleet.sh fetch

2. **A solution** is a line `SOLUTION n=52 u=.. r=.. a=[..] b=[..]` in `solutions_n52.txt`. Check it with
   exact integers; the script writes the design to a file:

       python3 check_solution.py gcp_results/<vm>/solutions_n52.txt

   `python3 class_of.py <design file>` prints the options with which `sieve52` finds a known design
   again in its class.

3. **Afterwards**, delete the VMs (and their boot disks) so all compute and disk charges stop:

       ./gcp_fleet.sh delete

## On an AWS EC2 Spot Instance

1. **Launch** one x86 instance with native AVX-512 and at least 1 GB of memory per vCPU (for example
   `c8a.48xlarge`: 192 physical Zen 5 cores, 384 GiB RAM), Amazon Linux 2023 (the default disk is enough),
   as a **Spot** instance with request type **persistent** and interruption behaviour **stop**. Check that
   your account's EC2 Spot vCPU quota (`L-34B43A08`) allows the instance size and that no AWS Organizations
   SCP denies `ec2:InstanceMarketType = spot`.

       aws ec2 run-instances --instance-type c8a.48xlarge --key-name <key> --security-group-ids <sg> \
         --image-id resolve:ssm:/aws/service/ami-amazon-linux-latest/al2023-ami-kernel-default-x86_64 \
         --instance-market-options '{"MarketType":"spot","SpotOptions":{"SpotInstanceType":"persistent","InstanceInterruptionBehavior":"stop"}}'

2. **Copy** `sieve3.c` and `run_ec2.sh` to a directory on the instance and go there.
3. **Measure**: `./run_ec2.sh build`, then `./run_ec2.sh bench` (two minutes). Multiply the hours it
   prints by the hourly price.
4. **Settings**: a file `run_ec2.conf` next to the script, for example

       BUDGET_HOURS=150
       ON_DONE="sudo shutdown -h now"
       STOP_AFTER=1

   `BUDGET_HOURS` ends the search after that many hours of searching (counted over all restarts);
   `ON_DONE` runs once when the search ends for any reason. A shutdown from inside the instance stops
   it and disables the Spot request, so the hourly charge ends; the disk is still charged until the
   instance is terminated.
5. **Start**: `./run_ec2.sh install` makes the search a service that starts at every boot.
   `./run_ec2.sh status` shows the place it has reached, the hours used and any solution.
   `sudo systemctl stop sieve52` stops it by hand; `sudo systemctl start sieve52` continues.
6. **Afterwards** terminate the instance and cancel the persistent Spot request in the console; a stopped
   instance with a persistent request is not gone.

On AWS, `run_ec2.sh` polls IMDSv2 (`169.254.169.254/latest/meta-data/spot/instance-action`) every 5 seconds
for the two-minute interruption notice.

## On any other Linux machine

The same `run_ec2.sh` commands (`build`, `bench`, `run`, `install`, `status`). Neither cloud metadata
endpoint responds, so `watch_spot` exits immediately and a signal (`kill`, Ctrl-C, shutdown) stops the
search cleanly in the same way.

## What was tested

- `sieve3.c` itself: see `../README.md`.
- Stopping and continuing: one range of 60 classes run in four parts (stopped by SIGTERM, by `kill -9`
  and by SIGINT) gives exactly the classes of an uninterrupted run, with the same counts; two classes
  were done twice after the `kill -9`.
- `run_ec2.sh`:
  - Tested on **GCP** (`debian-12`, `n2-highcpu-96`, Intel Ice Lake): `build`, `bench` (96 and 48 threads),
    `install` (systemd `sieve52.service`), `status`, and a live 4-VM Spot fleet (`sieve52-1..4` across
    `us-central1-a/b` and `us-east1-c/d`).
  - Tested on **AWS** (Amazon Linux 2023, `c8a.4xlarge`, AMD EPYC 9R45): `build` and `bench`.
  - Preemption handling tested against local stand-ins for both the GCP metadata service
    (`instance/preempted`) and the AWS EC2 IMDSv2 metadata service; stop by SIGTERM; budget cap; and
    resuming from `state52.txt`.
- **Not yet observed live:** an actual cloud-initiated Spot preemption and automatic recovery across a
  real GCP/AWS stop-and-restart cycle, and macOS or ARM builds.
