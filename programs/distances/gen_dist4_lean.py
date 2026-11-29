"""Writes the Lean files of ../../lean/dist: the distances between the runs of the designs with n - 4 columns
for 32, 40, 56 and 64 runs (dist_32_28, dist_40_36, dist_56_52, dist_64_60 of Section 4.7).

    python3 gen_dist4_lean.py [output folder]

The rows are checked in part files of 14 to 20 rows, because one `decide +kernel` over a whole design
needs more than 6 GB of memory at 56 runs.
"""
import os, sys
out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean', 'dist')
os.makedirs(out, exist_ok=True)
def w(name, text): open(os.path.join(out, name), 'w').write(text)

w('OLH_dist4_base.lean', '''import OLH_dist

/-!
Definitions for the distance checks of the designs with `n - 4` columns (`OLH_dist4.lean`).
Core Lean 4 only.
-/

namespace OLH

/-- Row `i` is at squared distance `d1` or `d2` from every other row. -/
def rowTwoDist (rows : List (List Int)) (d1 d2 : Int) (i : Nat) : Bool :=
  (List.range rows.length).all fun j =>
    i == j || (let d := sqdist (rows.getD i []) (rows.getD j []); d == d1 || d == d2)

/-- Some two different rows are at squared distance `d`. -/
def hasDist (rows : List (List Int)) (d : Int) : Bool :=
  (List.range rows.length).any fun i =>
    (List.range rows.length).any fun j =>
      i != j && sqdist (rows.getD i []) (rows.getD j []) == d

theorem block_cover (P : Nat → Prop) (lo len : Nat) (h : ∀ t, t < len → P (lo + t)) :
    ∀ i, lo ≤ i → i < lo + len → P i := by
  intro i h1 h2
  have h3 := h (i - lo) (by omega)
  have e : lo + (i - lo) = i := by omega
  rw [e] at h3
  exact h3

end OLH
''')
opts = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
# tag, Lean name of the design, module, runs, 2S, 2S(n-4)/n, rows per part file
designs = [('32', 'fc32', 'FC32_d', 32, 21824, 19096, 16), ('40', 'fc40', 'FC40_d', 40, 42640, 38376, 20),
           ('56', 'fc56', 'FC56_d', 56, 117040, 108680, 14), ('64', 'rule64', 'R64_d', 64, 174720, 163800, 16)]
final_imports = []; final_body = []
for tag, name, mod, n, d1, d2, step in designs:
    S = n * (n * n - 1) // 3
    assert d1 == 2 * S and d2 * n == 2 * S * (n - 4)
    k = n - 4
    for p, lo in enumerate(range(0, n, step)):
        ln = min(step, n - lo); fn = f'OLH_dist4_{tag}_p{p}'
        w(fn + '.lean', f"import OLH_dist4_base\nimport {mod}\n\nnamespace OLH\n{opts}\ntheorem dist4_{tag}_b{lo} : ∀ t, t < {ln} → rowTwoDist {name} {d1} {d2} ({lo} + t) = true := by decide +kernel\n\nend OLH\n")
        final_imports.append(fn)
    s = f"/-- Every two different runs of the design with {n} runs and {k} columns are at squared distance {d1} or {d2}. -/\ntheorem dist_{n}_{k} : ∀ i, i < {n} → rowTwoDist {name} {d1} {d2} i = true := by\n  intro i hi\n"
    for lo in range(0, n, step):
        ln = min(step, n - lo)
        s += f"  by_cases h{lo} : i < {lo + ln}\n  · exact block_cover (fun i => rowTwoDist {name} {d1} {d2} i = true) {lo} {ln} dist4_{tag}_b{lo} i (by omega) (by omega)\n"
    s += "  omega\n\n"
    s += f"/-- Both distances occur. -/\ntheorem dist_{n}_{k}_both : (hasDist {name} {d1} && hasDist {name} {d2}) = true := by decide +kernel\n\n"
    final_body.append(s)
fin = "".join(f"import {m}\n" for m in final_imports) + '''
/-!
Distances between the runs of the designs with `n - 4` columns for 32, 40, 56 and 64 runs
(`fc32`, `fc40`, `fc56` of Section 4.5 and `rule64` of Section 4.3).  In the integer scaling every two
different runs are at squared distance `2S` or `2S(n - 4)/n`, where `S = n(n² - 1)/3` is the squared
length of a column, and both values occur:
21824 or 19096 for 32 runs, 42640 or 38376 for 40, 117040 or 108680 for 56, 174720 or 163800 for 64.
The rows are checked in the part files `OLH_dist4_*_p*.lean`.
Core Lean 4 only; no `sorry`, no `native_decide`.
-/

namespace OLH
''' + opts + "\n" + "".join(final_body) + "end OLH\n\n" + "".join(f"#print axioms OLH.dist_{n}_{n - 4}\n#print axioms OLH.dist_{n}_{n - 4}_both\n" for _, _, _, n, _, _, _ in designs)
w('OLH_dist4.lean', fin)
