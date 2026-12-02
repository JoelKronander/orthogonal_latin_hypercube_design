# Running the search for 52 runs

`sieve3.c` searches for an orthogonal Latin hypercube with 52 runs and 50 columns (two circulant blocks of
order 25 with a border).

**Note of 1 December 2026.** A design with 52 runs and 50 columns has been found, by an optimised version of
this search: `designs/olh52_50.txt`, checked in Lean in `theorem2_a`. The smallest open case of
Conjecture 1 is now 88 runs. The rest of this file describes the search as it was planned before that.

The search
is exhaustive inside each class it takes, but which class holds a solution is not known, so the time to
the first solution is a matter of chance. `run_ec2.sh` runs it so that it survives being stopped.

## What to expect

Measured on two 2.3 GHz cloud cores: 2.1 core-seconds per class, 0.75 GB of memory per thread.
In the Gaussian model one solution is expected in 1.9·10⁷ classes; at 40 runs the model was 2.2 times
too optimistic (on four solutions only), which would make it 4.1·10⁷ classes. That is 10,800 to 23,800
core-hours on those cores. After one "expected solution" of searching the chance of a hit is 63%, after
two 86%. `./run_ec2.sh bench` measures the machine at hand and prints the hours for it.

## On an AWS EC2 Spot Instance

1. **Launch** one x86 instance with many cores and at least 1 GB of memory per vCPU (for example
   c8a.48xlarge: 192 vCPUs), Amazon Linux 2023 (the default disk is enough), as a **Spot** instance with request type
   **persistent** and interruption behaviour **stop**. With "stop" the disk is kept when AWS takes the
   capacity back, the instance is started again when capacity returns, and the search continues from
   its file. The account's Spot vCPU quota must allow the instance size. From the command line this is
   (not run by us; check the names for your account and region):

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
6. **A solution** is a line `SOLUTION n=52 u=.. r=.. a=[..] b=[..]` in `solutions_n52.txt`.
   `python3 check_solution.py solutions_n52.txt` checks it with exact integers and writes the design;
   `gen_lean.py` then gives the Lean file, as for 40 runs.
7. **Afterwards** terminate the instance and cancel the Spot request in the console; a stopped instance
   with a persistent request is not gone.

What happens at an interruption: AWS announces it two minutes ahead in the instance metadata. The script
asks every five seconds; on the notice it tells the search to stop, every thread finishes its class
(two seconds), and the place to continue is written to `state52.txt`. If the machine disappears without
notice, at most the last 20 seconds are done again.

Several machines: give each its own range in `run_ec2.conf`, for example `FIRST=0`, `FIRST=1000000000`,
`FIRST=2000000000` (there are 1.05·10¹⁰ classes; one 192-vCPU machine does about 3·10⁵ per hour).

## On any other Linux machine

The same commands. There is no interruption notice; a signal (`kill`, Ctrl-C, a shutdown) stops the search
cleanly in the same way.

## What was tested

- `sieve3.c` itself: see `../README.md`.
- Stopping and continuing: one range of 60 classes run in four parts (stopped by SIGTERM, by `kill -9`
  and by SIGINT) gives exactly the classes of an uninterrupted run, with the same counts; two classes
  were done twice after the `kill -9`.
- `run_ec2.sh`: `build`, `bench`, and `run` against a stand-in for the metadata service that issues an
  interruption notice; a stop by SIGTERM; running to the end of a range; the budget; a second start
  after the end.
- **Not tested: anything on AWS itself** (the launch command, the real metadata service, the automatic
  restart of a stopped Spot instance), the systemd service, and macOS or ARM.
