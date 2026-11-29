# Independent checks of a list of 8-column designs with 12 runs written by another program.
#   usage: python3 -I listcheck.py designs.txt my_design.txt
# 1. every design is an orthogonal Latin hypercube whose first column is sorted;
# 2. all "first column sorted" forms of the designs (any column, either sign, re-sorted): how many
#    distinct ones, how many classes up to run order, column order and signs, and the class sizes;
# 3. is my own design among them;
# 4. for one design of each class: no further column is orthogonal to all eight (meet in the middle).
import sys, itertools
import numpy as np
n=12; k=8; lev=list(range(-(n-1),n,2))
def read(fn):
    out=[]; cur=[]
    for line in open(fn):
        t=line.split()
        if not t:
            if cur: out.append(cur); cur=[]
            continue
        cur.append([int(x) for x in t])
    if cur: out.append(cur)
    return out
designs=read(sys.argv[1])
print("designs in file:",len(designs))
def canon(col):   # one of each +/- pair: first entry negative
    return tuple(col) if col[0]<0 else tuple(-x for x in col)
def forms(rows):
    cols=[tuple(c) for c in zip(*rows)]
    res=set()
    for j in range(k):
        for s in (1,-1):
            c=[s*x for x in cols[j]]
            order=sorted(range(n),key=lambda r:c[r])
            res.add(frozenset(canon([cols[t][r] for r in order]) for t in range(k) if t!=j))
    return res
ok=True
for rows in designs:
    assert len(rows)==n and all(len(r)==k for r in rows)
    cols=list(zip(*rows))
    ok&=list(cols[0])==lev
    ok&=all(sorted(c)==lev for c in cols)
    ok&=all(sum(a*b for a,b in zip(cols[i],cols[j]))==0 for i,j in itertools.combinations(range(k),2))
print("1. all are orthogonal Latin hypercubes with sorted first column:",ok)
own=[frozenset(canon(c) for c in list(zip(*rows))[1:]) for rows in designs]
print("   distinct designs in file:",len(set(own)))
allforms={}; classes=[]
for i,rows in enumerate(designs):
    f=forms(rows)
    hit={allforms[x] for x in f if x in allforms}
    if hit:
        assert len(hit)==1
        cid=hit.pop()
    else:
        cid=len(classes); classes.append(f)
    for x in f: allforms[x]=cid
    assert f==classes[cid] or f<=classes[cid] or classes[cid]<=f
    classes[cid]=classes[cid]|f
from collections import Counter
print("2. distinct 'first column sorted' forms:",len(allforms))
print("   classes:",len(classes),"  class sizes:",dict(sorted(Counter(len(c) for c in classes).items())))
print("   forms that are in the file itself:",sum(1 for x in set(own) if x in allforms),"of",len(set(own)))
mine=read(sys.argv[2])[0]
mf=forms(mine)
print("3. my OLH(12, 8): its",len(mf),"forms all in the list:",all(x in allforms for x in mf))
# 4. ninth column
perms=np.array(list(itertools.permutations(range(6))),dtype=np.int64)       # 720 x 6
subsets=[s for s in itertools.combinations(range(n),6)]
L=np.array(lev,dtype=np.int64)
def ninth(rows):
    D=np.array(rows,dtype=np.int64)            # 12 x 8
    top,bot=D[:6],D[6:]
    found=0
    for S in subsets:
        Sc=[i for i in range(n) if i not in S]
        a=L[list(S)][perms] @ top               # 720 x 8 partial inner products
        b=L[Sc][perms] @ bot
        ka={tuple(r) for r in a.tolist()}
        for r in (-b).tolist():
            if tuple(r) in ka: found+=1
    return found
tot=0
reps=[]
seen=set()
for i,rows in enumerate(designs):
    cid=allforms[own[i]]
    if cid in seen: continue
    seen.add(cid); reps.append(rows)
for rows in reps:
    tot+=ninth(rows)
print("4. classes tested for a ninth column:",len(reps)," columns orthogonal to all eight:",tot)
