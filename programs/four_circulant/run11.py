import sys, json, subprocess
import numpy as np
import run7
n = int(sys.argv[1]); L = sys.argv[2]; m1 = sys.argv[3]; trials = sys.argv[4]; nseeds = int(sys.argv[5])
borders = json.load(open(f"b11_{n}.json"))
for seed in range(nseeds):
    b = borders[seed % len(borders)]
    fs = f"/tmp/s11_{n}_{seed}.spec"; run7.spec(n, b, seed, fs)
    p = subprocess.run([run7.os.path.join(run7.HERE, "mitm"), fs, L, m1, str(seed + 1), trials], capture_output=True, text=True)
    if p.returncode != 0: print("seed", seed, "no solution", flush=True); continue
    r = json.loads(p.stdout); X = run7.build(b["K"], r["seqs"]); ok = run7.check(X, n)
    print(n, "seed", seed, X.shape, "OLH" if ok else "FAILED", flush=True)
    if ok:
        json.dump({"n": n, "k": int(X.shape[1]), "border": b, "seqs": r["seqs"], "rows": X.tolist()}, open(f"d11_{n}.json", "w"))
        print("seqs", r["seqs"]); print("K", b["K"]); break
