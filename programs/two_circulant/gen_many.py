import json, re, glob, os, numpy as np
def levels(n): return list(range(-(n-1),n,2))
def check(X,n):
    X=np.array(X); k=X.shape[1]; G=X.T@X
    assert X.shape[0]==n and all(sorted(X[:,j].tolist())==levels(n) for j in range(k)), n
    assert not (G-np.diag(np.diag(G))).any(), n
D={tuple(map(int,k.split(','))):v for k,v in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs', 'all_designs.json'))).items()}
best={}
for (n,k),v in D.items():
    if n not in best or k>best[n][0]: best[n]=(k,v['X'],v['kind'])
# 33 runs, 10 columns: the 16-run design on top of the 17-run design (levels: odd and even centred integers)
X16=np.array(best[16][1])[:, :10]; X17=np.array(best[17][1])[:, :10]
X33=np.vstack([2*X16, X17*2]).tolist()          # X17 is already doubled (even -16..16); doubling again gives the 33-run scaling
check(X33,33); best[33]=(10,X33,'16-run design on top of 17-run design')
bases=[15,16,17,19,20,21,23,24,25,27,28,29,31,32,33,35,36,37,39,40,41,43,44,45,53]
def lean(M): return "[\n"+",\n".join("  ["+", ".join(str(int(v)) for v in r)+"]" for r in M)+"\n]"
src='''import OLH_stack
import OLH_upper

/-!
Many columns.

* `olh_16_14`: an orthogonal Latin hypercube with 16 runs and 14 columns.  With `no_saturated_of_four_dvd`
  this gives `kstar_16`: the largest number of columns for 16 runs is exactly 14.
* `olh_28_26` and `kstar_28`: the same for 28 runs and 26 columns.
* `olh_15_10`, `olh_17_10`, `olh_19_14`, `olh_20_10`, `olh_23_18`, `olh_24_18`, `olh_25_18`, `olh_27_22`,
  `olh_29_26`, ...: designs with 9 to 26 columns for the run sizes 15 to 45 and 53 (`m15`, `m16`, ...),
  each checked by the kernel.
* `exists_olh_9`: nine orthogonal columns for every run size n >= 15 with n not congruent to 2 mod 4.
* `exists_olh_10`: ten orthogonal columns for the same run sizes except n = 21.

The two general statements use the stacking step of `OLH_stack.lean` (Lemma 1 of the paper) with `c = 4`,
which adds 32 runs to a design with at most 16 columns.
Core Lean 4 only, checked with Lean 4.36.0.  No `sorry`, no `native_decide`.
-/

namespace OLH

/-- Keeping the first `k` entries of every row does not change column `j < k`. -/
theorem col_map_take (rows : List (List Int)) (k j : Nat) (hj : j < k) :
    col (rows.map (List.take k)) j = col rows j := by
  simp only [col, List.map_map]
  apply List.map_congr_left
  intro r _
  simp [List.getD_eq_getElem?_getD, hj]

/-- If `k ≤ 16` columns are possible with `n0` runs, they are possible with `n0 + 32 t` runs, for every `t`:
`stack_pow_iter` with `c = 4`. -/
theorem exists_family_le16 (k n0 : Nat) (hk : k ≤ 16) (h : ∃ D : List (List Int), IsOLH n0 k D) (t : Nat) :
    ∃ D : List (List Int), IsOLH (n0 + 32 * t) k D :=
  stack_pow_iter 4 n0 k (by decide) hk h t

/-- Keeping the first `j` columns of a design keeps it an orthogonal Latin hypercube. -/
theorem isOLH_take (n k j : Nat) (hjk : j ≤ k) (rows : List (List Int)) (h : IsOLH n k rows) :
    IsOLH n j (rows.map (List.take j)) := by
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  refine ⟨by simp [hlen], ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    rw [List.length_take, hrow r' hr']; exact Nat.min_eq_left hjk
  · intro i hi
    rw [col_map_take _ j i hi]; exact hperm i (by omega)
  · intro a ha b hb hab
    rw [col_map_take _ j a ha, col_map_take _ j b hb]; exact horth a (by omega) b (by omega) hab

theorem exists_fewer {n k j : Nat} (hjk : j ≤ k) (h : ∃ D : List (List Int), IsOLH n k D) :
    ∃ D : List (List Int), IsOLH n j D :=
  let ⟨D, hD⟩ := h
  ⟨D.map (List.take j), isOLH_take n k j hjk D hD⟩

'''
for n in bases:
    k,X,kind=best[n]; check(X,n)
    src+="/-- %d runs, %d columns (%s). -/\ndef m%d : List (List Int) := %s\n\ntheorem olh_%d_%d : IsOLH %d %d m%d := by unfold IsOLH; decide +kernel\n\n"%(n,k,kind,n,lean(X),n,k,n,k,n)
k16=best[16][0]; assert k16==14
src+='''/-- **The largest number of columns for 16 runs is exactly 14.** -/
theorem kstar_16 : (∃ D : List (List Int), IsOLH 16 14 D) ∧ ¬ ∃ D : List (List Int), IsOLH 16 15 D :=
  ⟨⟨m16, olh_16_14⟩, fun ⟨D, h⟩ => no_saturated_of_four_dvd 16 (by omega) (by decide) D h⟩

'''
assert best[28][0]==26
src+='''/-- **The largest number of columns for 28 runs is exactly 26.** -/
theorem kstar_28 : (∃ D : List (List Int), IsOLH 28 26 D) ∧ ¬ ∃ D : List (List Int), IsOLH 28 27 D :=
  ⟨⟨m28, olh_28_26⟩, fun ⟨D, h⟩ => no_saturated_of_four_dvd 28 (by omega) (by decide) D h⟩

'''
res={r:None for r in range(32) if r%4!=2}
def family(kk,name,bases_k,extra_hyp,doc):
    # residue -> smallest base with at least kk columns
    byres={}
    for n in sorted(bases_k):
        if best[n][0]>=kk and n%32 not in byres: byres[n%32]=n
    rs=sorted(r for r in range(32) if r%4!=2); assert all(r in byres for r in rs),(kk,[r for r in rs if r not in byres])
    s="/-- %s -/\ntheorem %s (n : Nat) (hn : 15 ≤ n) (h : n %% 4 ≠ 2)%s :\n    ∃ D : List (List Int), IsOLH n %d D := by\n"%(doc,name,extra_hyp,kk)
    s+="  have h32 : "+" ∨ ".join("n %% 32 = %d"%r for r in rs)+" := by omega\n"
    s+="  rcases h32 with "+" | ".join("h32" for r in rs)+"\n"
    for r in rs:
        n0=byres[r]
        s+="  · obtain ⟨t, rfl⟩ : ∃ t, n = %d + 32 * t := ⟨(n - %d) / 32, by omega⟩\n"%(n0,n0)
        s+="    exact exists_family_le16 %d %d (by omega) (exists_fewer (by omega) ⟨m%d, olh_%d_%d⟩) t\n"%(kk,n0,n0,n0,best[n0][0])
    return s+"\n"
src+=family(9,'exists_olh_9',[b for b in bases if b!=53],'',"**Nine orthogonal columns** for every run size `n ≥ 15` with `n ≢ 2 (mod 4)`.")
src+=family(10,'exists_olh_10',bases,' (h21 : n ≠ 21)',"**Ten orthogonal columns** for every run size `n ≥ 15` with `n ≢ 2 (mod 4)`, except `n = 21`.")
src+="#print axioms kstar_16\n#print axioms kstar_28\n#print axioms exists_olh_9\n#print axioms exists_olh_10\n\nend OLH\n"
open('OLH_many.lean','w').write(src)
print(len(src.split("\n")),"lines;", {n:best[n][0] for n in bases})
json.dump({str(n):dict(k=best[n][0],kind=best[n][2],X=best[n][1]) for n in bases},open('many_bases.json','w'))
