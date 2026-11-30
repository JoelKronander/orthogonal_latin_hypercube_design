# enum7 for the types with seven singles and no border-only pair.  usage: enum7s.py n maxK [z]
import sys, itertools, json, random
import numpy as np
from border6 import levels, find_K
from enum6all import cols_of
from enum7 import tables
n=int(sys.argv[1]); maxK=int(sys.argv[2]); z=int(sys.argv[3]) if len(sys.argv)>3 else 0
q=(n-7)//4; lev=levels(n); N=2*sum(v*v for v in lev); rng=random.Random(1)
A,meta=tables(q,7,z); print("table rows",len(A),flush=True)
ms=[]
for sv in itertools.combinations(lev,7):
    rho=sum(v*v for v in sv); R=N-q*rho
    if R<0 or 4*R>7*rho: continue
    ms.append((sv,rho,R))
rng.shuffle(ms); out=[]; passN=0; valsN=0
for sv,rho,R in ms:
    sig=A@np.array(sv,dtype=np.int64); idx=np.nonzero((sig*sig).sum(axis=1)==R)[0]
    if len(idx)==0: continue
    valsN+=1
    for i in idx:
        passN+=1
        assign,signs=meta[i]; sg=[[],[],[],[]]
        for v,x,s in zip(sv,assign,signs): sg[x].append(s*v)
        K=find_K(cols_of(sg,()),7)
        if K is not None:
            out.append({"n":n,"q":q,"f":7,"zero_in":z,"singles":sg,"absent":[],"rho":rho,"K":K.tolist()})
            print(json.dumps(out[-1]),flush=True)
            if len(out)>=3: break
    if len(out)>=3 or passN>maxK: break
print(n,"multisets",len(ms),"valsN",valsN,"passN",passN,"K",len(out))
if out: json.dump(out,open(f"b7_{n}.json","w"))
