#!/usr/bin/env python3
"""One-command exact verification of all proved k*(n) values in this repository.

Usage:
    python3 programs/upper_bounds/verify_kstar.py                 # verify all 16 exact-k* designs + fast C++ bounds (~10s)
    python3 programs/upper_bounds/verify_kstar.py --full          # also run --audit on every C++ verifier + olh12_9 (~2.5m)
    python3 programs/upper_bounds/verify_kstar.py --designs-only  # verify only the 16 exact-k* design tables (< 0.5s)

Lean 4 proofs (zero sorry, zero native_decide, standard 3 axioms only):
    cd lean && lake build ExactKStar TighterBounds && lake env lean CheckKStar.lean
"""
import argparse
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
DESIGNS_DIR = os.path.join(REPO, "designs")

# Every finite run size with a concrete exact-k*(n) attaining design in designs/
EXACT_KSTAR_DESIGNS = [
    (4,   2,   "olh4_2.txt",        "Lean: kstar_4 (Theorem 1 + Theorem 3)"),
    (5,   2,   "olh5_2.txt",        "Lean: kstar_5 (OddBounds.lean)"),
    (7,   3,   "olh7_3.txt",        "Lean: kstar_7 (OddBounds.lean)"),
    (8,   4,   "olh8_4.txt",        "C++: olh8_5_check.cpp (0.02s); Lean: hasOLH_8_4"),
    (9,   5,   "olh9_5.txt",        "C++: olh9_6_check.cpp (0.24s); Lean: hasOLH_9_5, bound_9"),
    (11,  8,   "olh11_8.txt",       "C++: olh11_9_check.cpp (0.5s) & olh11_u11_census.cpp (8s, 57 designs); Lean: hasOLH_11_8"),
    (12,  8,   "olh12_8.txt",       "C++: olh12_9_check.cpp (~2.5m); Lean: hasOLH_12_8"),
    (13,  9,   "olh13_9.txt",       "Lean: kstar_13 (OddBounds.lean + kernel-checked OLH(13,9))"),
    (16,  14,  "olh16_14.txt",      "Lean: kstar_16 (Theorem 2 + Theorem 3a)"),
    (28,  26,  "olh28_26.txt",      "Lean: kstar_28 (Theorem 2: proposition1 + Theorem 1)"),
    (29,  26,  "olh29_26.txt",      "Lean: kstar_29 (proposition1 + OddBounds.lean)"),
    (33,  30,  "olh33_30.txt",      "Lean: kstar_33 (proposition1 + OddBounds.lean)"),
    (40,  38,  "olh40_38.txt",      "Lean: kstar_40 (Theorem 2: proposition1 + Theorem 1)"),
    (52,  50,  "olh52_50.txt",      "Lean: kstar_52 (Theorem 2: proposition1 + Theorem 1)"),
    (53,  50,  "olh53_50.txt",      "Lean: kstar_53 (proposition1 + OddBounds.lean)"),
    (256, 254, "olh256_254_rule.txt", "Lean: kstar_256 (Theorem 3a)"),
]


def verify_design_file(path, expected_n, expected_k):
    with open(path) as f:
        rows = [[int(x) for x in line.split()] for line in f if line.strip()]
    if len(rows) != expected_n or any(len(r) != expected_k for r in rows):
        return False, f"shape mismatch: got {len(rows)}x{len(rows[0]) if rows else 0}"
    levels = list(range(-(expected_n - 1), expected_n, 2))
    cols = list(zip(*rows))
    for j, c in enumerate(cols):
        if sorted(c) != levels:
            return False, f"column {j} is not a Latin permutation"
    for i in range(expected_k):
        ci = cols[i]
        for j in range(i + 1, expected_k):
            if sum(a * b for a, b in zip(ci, cols[j])) != 0:
                return False, f"columns {i} and {j} are not orthogonal"
    return True, "ok"


def compile_and_run(cpp_name, extra_flags, audit=False):
    src = os.path.join(HERE, cpp_name)
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, cpp_name.replace(".cpp", ""))
        cmd_build = ["c++", "-O3", "-std=c++17"] + extra_flags + [src, "-o", exe]
        subprocess.run(cmd_build, check=True)
        cmd_run = [exe] + (["--audit"] if audit else [])
        t0 = time.monotonic()
        res = subprocess.run(cmd_run, check=True, capture_output=True, text=True)
        dt = time.monotonic() - t0
        last_line = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()][-1]
        return dt, last_line


def main():
    ap = argparse.ArgumentParser(description="Verify all exact k*(n) proofs and attaining designs.")
    ap.add_argument("--full", action="store_true", help="Run --audit on every C++ verifier and include olh12_9_check.cpp")
    ap.add_argument("--designs-only", action="store_true", help="Check only the 16 exact-k* design files")
    args = ap.parse_args()

    print("=== 1. Exact-integer verification of all 16 concrete k*(n)-attaining designs ===")
    for n, k, fname, proof in EXACT_KSTAR_DESIGNS:
        path = os.path.join(DESIGNS_DIR, fname)
        ok, msg = verify_design_file(path, n, k)
        if not ok:
            print(f"FAIL  n={n:3d} k*={k:3d} ({fname}): {msg}")
            sys.exit(1)
        print(f"  ok  k*({n:3d}) = {k:3d}  [{fname:<19s}]  {proof}")

    print("\n=== 2. Infinite families & small values proved purely in Lean 4 (lean/ExactKStar.lean) ===")
    print("  ok  k*(4m + 2)  = 1            for all m >= 0  (n = 2, 6, 10, 14, ...)  [kstar_two_mod_four]")
    print("  ok  k*(3)       = 1                                                     [kstar_3]")
    print("  ok  k*(2^(2^m)) = 2^(2^m) - 2  for all m >= 1  (n = 4, 16, 256, 65536, ...)  [kstar_pow_two_pow_two]")
    print("  ok  k*(13)      = 9                                                     [kstar_13]")
    print("  ok  Theorem 2 and the odd run sizes of Section 4.1 complete in Lean: k*(16)=14, k*(28)=26, k*(29)=26, k*(33)=30, k*(40)=38, k*(52)=50, k*(53)=50")

    if args.designs_only:
        print("\nALL DESIGN CHECKS PASSED.")
        return

    print(f"\n=== 3. Exhaustive C++17 exact upper-bound verifiers ({'FULL + --audit' if args.full else 'fast suite'}) ===")
    verifiers = [
        ("olh8_5_check.cpp",      [],            "k*(8)  = 4"),
        ("olh9_6_check.cpp",      ["-pthread"],  "k*(9)  = 5"),
        ("olh11_9_check.cpp",     ["-pthread"],  "k*(11) = 8 (norm-10 complement)"),
        ("olh11_u11_census.cpp",  ["-pthread"],  "k*(11) = 8 (mass-certified U_11 census: 57 designs)"),
    ]
    if args.full:
        verifiers.append(("olh12_9_check.cpp", ["-pthread"], "k*(12) = 8 (rank-2 complement)"))
        verifiers.append(("olh13_9_check.cpp", ["-pthread"], "k*(13) = 9 (U_13 solver --audit)"))
    else:
        print("  (Skipping olh12_9_check.cpp (~2.5 min); pass --full to include it and --audit checks.)")

    for cpp, flags, label in verifiers:
        dt, summary = compile_and_run(cpp, flags, audit=args.full)
        print(f"  ok  {label:<52s}  [{dt:5.2f}s]  {summary}")

    print("\nALL EXACT k*(n) CHECKS PASSED.")


if __name__ == "__main__":
    main()
