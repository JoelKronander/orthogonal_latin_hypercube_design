# Lean files for a rule-based design: R<n>_d.lean (the design), R<n>_p<i>.lean (G columns each), R<n>.lean.
# usage: gen_rule_lean.py design.npy outdir G [only_part]
import sys, numpy as np
X = np.load(sys.argv[1]); n, k = X.shape; out = sys.argv[2]; G = int(sys.argv[3])
nm = f"rule{n}"; CH = 8
opts = ["namespace OLH", "", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", ""]
rows = X.tolist(); chunks = [rows[i:i + CH] for i in range(0, n, CH)]
T = ["import FCbase", "", f"/-! {n} runs, {k} columns: the design X = F R of the rule for n = 2^(2^k) (script `rule.py`). -/", ""] + opts
for c, ch in enumerate(chunks):
    T.append(f"def {nm}_{c} : List (List Int) := [\n" + ",\n".join("  [" + ", ".join(map(str, r)) + "]" for r in ch) + "]\n")
T.append(f"def {nm} : List (List Int) := " + " ++ ".join(f"{nm}_{c}" for c in range(len(chunks))) + "\n")
T.append(f"theorem {nm}_len : {nm}.length = {n} := by decide +kernel")
T.append(f"theorem {nm}_rows : ∀ r ∈ {nm}, r.length = {k} := by decide +kernel")
T += ["", "end OLH", ""]
open(f"{out}/R{n}_d.lean", "w").write("\n".join(T))
parts = [list(range(s, min(s + G, k))) for s in range(0, k, G)]
for pi, cols in enumerate(parts):
    T = [f"import R{n}_d", "", f"/-! Columns {cols[0]}–{cols[-1]} of the {n}-run design. -/", ""] + opts
    for j in cols:
        T.append(f"theorem {nm}_c{j} : (col {nm} {j}).Perm (levels {n}) := by decide +kernel")
        T.append(f"theorem {nm}_g{j} : rowOK (gramRow {nm} {j} {k}) {j} {k} = true := by decide +kernel")
    T += ["", "end OLH", ""]
    open(f"{out}/R{n}_p{pi}.lean", "w").write("\n".join(T))
T = [f"import R{n}_p{pi}" for pi in range(len(parts))] + ["", f"/-! The {n}-run design with {k} columns is an orthogonal Latin hypercube. -/", ""] + opts
T.append(f"theorem {nm}_cols : ∀ j, j < {k} → (col {nm} j).Perm (levels {n})")
for j in range(k): T.append(f"  | {j}, _ => {nm}_c{j}")
T.append(f"  | j + {k}, h => absurd h (by omega)")
T.append(f"theorem {nm}_orth : ∀ i, i < {k} → ∀ j, j < {k} → i ≠ j → dot (col {nm} i) (col {nm} j) = 0")
for i in range(k): T.append(f"  | {i}, _ => orth_of_rowOK {nm} {i} {k} {nm}_rows {nm}_g{i}")
T.append(f"  | i + {k}, h => absurd h (by omega)")
T.append(f"theorem olh_{n}_{k} : IsOLH {n} {k} {nm} := ⟨{nm}_len, {nm}_rows, {nm}_cols, {nm}_orth⟩")
T += ["", "end OLH", ""]
open(f"{out}/R{n}.lean", "w").write("\n".join(T))
print(len(parts))
