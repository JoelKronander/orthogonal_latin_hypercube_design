"""Orthogonal Latin hypercubes from two circulant blocks and a border.
    X = [[A, B], [-B^T, A^T], [V1 1^T | V2 1^T]],   A = circ(a), B = circ(b) of order q,  n = 2q + f runs, 2q columns.
Columns of the first group hold the levels a, -b, V1; of the second group b, a, V2.
Orthogonal  <=>  PAF_a(s) + PAF_b(s) = -|V1|^2 for s = 1..q/2   and   V1 . V2 = 0   (|V1| = |V2| follows).
Every +- pair of levels {m, -m} gets one of the types
   A: both in a;  B: both in b;  b+/b-: one of them in b, the same one in V1, its negative in V2;
   a+/a-: one of them in a, the other in V1 and in V2;  R: both in V1 and in V2.
The program lists every assignment of types with the right sizes that passes the sum condition
   (sum a)^2 + (sum b)^2 + q |V1|^2 = N   and has an ordering of the border with V1 . V2 = 0,
and for each one meets in the middle over the arrangements of a and of b.
usage: tcb.py n q [maxsol] [maxconf]"""
import sys, itertools, json, time, os
import numpy as np
def run(n,q,maxsol=1,maxconf=10**9,verbose=True,rng=None):
    f=n-2*q; odd=n%2==1
    mags=list(range(1,(n-1)//2+1)) if odd else list(range(1,n,2))
    lv=sorted(([0] if odd else [])+mags+[-m for m in mags]); N=sum(v*v for v in lv); m_=q//2
    types=['A','B','b+','b-','a+','a-','R']
    sols=[]; nconf=0; t0=time.time()
    zero_opts=['A','B','R'] if odd else [None]
    perms=np.array(list(itertools.permutations(range(1,q))),dtype=np.int8) if q<=9 else None
    def pafs(vals):
        # all arrangements with vals[0] first: array (cnt, m_) of PAF(1..m_)
        v=np.array(vals,dtype=np.int64)
        P=np.concatenate([np.zeros((len(perms),1),dtype=np.int8),perms],axis=1)
        arr=v[P]                                                   # cnt x q
        out=np.stack([(arr*np.roll(arr,-s,axis=1)).sum(axis=1) for s in range(1,m_+1)],axis=1)
        return arr,out
    def rec(i,assign,ca,cb,cf):
        nonlocal nconf
        if len(sols)>=maxsol or nconf>=maxconf: return
        if ca>q or cb>q or cf>f: return
        rem=len(mags)-i
        if ca+cb+cf+2*rem<n-(1 if odd else 0) - 0 and False: return
        if i==len(mags):
            for z in zero_opts:
                a_=ca+(z=='A'); b_=cb+(z=='B'); f_=cf+(z=='R')
                if a_!=q or b_!=q or f_!=f: continue
                Sa=[];Sb=[];Ub=[];R=[]
                for m,t in zip(mags,assign):
                    if t=='A': Sa+=[m,-m]
                    elif t=='B': Sb+=[m,-m]
                    elif t=='b+': Sb.append(m); Ub.append(m)
                    elif t=='b-': Sb.append(-m); Ub.append(-m)
                    elif t=='a+': Sa.append(m); R.append(-m)
                    elif t=='a-': Sa.append(-m); R.append(m)
                    else: R+=[m,-m]
                if z=='A': Sa.append(0)
                elif z=='B': Sb.append(0)
                elif z=='R': R.append(0)
                V1=Ub+R; V2=[-u for u in Ub]+R; c=sum(v*v for v in V1)
                if sum(Sa)**2+sum(Sb)**2+q*c!=N: continue
                order=border_order(V1,V2)
                if order is None: continue
                nconf+=1
                if q>9:
                    import subprocess
                    cap=os.environ.get('TCM_CAP','4000000')
                    p_=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'tcm'),str(q),str(c),cap,str(nconf)]+[str(v) for v in Sa]+[str(v) for v in Sb],capture_output=True,text=True)
                    L_=p_.stdout.split('\n')
                    if L_ and L_[0]=='FOUND':
                        a=[int(v) for v in L_[1].split()]; b=[int(v) for v in L_[2].split()]
                        X=build(a,b,V1,[V2[order[r]] for r in range(f)],q); ok=check(X,n)
                        sols.append(dict(n=n,q=q,a=a,b=b,V1=V1,V2=[V2[order[r]] for r in range(f)],ok=ok))
                        if verbose: print("FOUND n=%d k=%d  a=%s b=%s border=%s check=%s  (configuration %d, %.1fs)"%(n,2*q,a,b,list(zip(V1,[V2[order[r]] for r in range(f)])),ok,nconf,time.time()-t0),flush=True)
                    if len(sols)>=maxsol or nconf>=maxconf: return
                    continue
                arrA,pa=pafs(Sa); arrB,pb=pafs(Sb)
                tab={}
                for idx,row in enumerate(map(tuple,pa.tolist())): tab.setdefault(row,idx)
                for jdx,row in enumerate(pb.tolist()):
                    key=tuple(-c-x for x in row)
                    if key in tab:
                        a=arrA[tab[key]].tolist(); b=arrB[jdx].tolist()
                        X=build(a,b,V1,[V2[order[r]] for r in range(f)],q)
                        ok=check(X,n)
                        sols.append(dict(n=n,q=q,a=a,b=b,V1=V1,V2=[V2[order[r]] for r in range(f)],ok=ok))
                        if verbose: print("FOUND n=%d k=%d  a=%s b=%s border=%s check=%s  (configuration %d, %.1fs)"%(n,2*q,a,b,list(zip(V1,[V2[order[r]] for r in range(f)])),ok,nconf,time.time()-t0),flush=True)
                        break
                if len(sols)>=maxsol or nconf>=maxconf: return
            return
        order_types=types[:]
        if rng is not None: rng.shuffle(order_types)
        for t in order_types:
            da=2 if t=='A' else (1 if t in('a+','a-') else 0)
            db=2 if t=='B' else (1 if t in('b+','b-') else 0)
            df=2 if t=='R' else (1 if t in('a+','a-','b+','b-') else 0)
            rec(i+1,assign+[t],ca+da,cb+db,cf+df)
    rec(0,[],0,0,0)
    if verbose: print("n=%d q=%d f=%d: configurations passing the sum and border conditions: %d; designs: %d  (%.1fs)"%(n,q,f,nconf,len(sols),time.time()-t0),flush=True)
    return sols,nconf
def border_order(V1,V2):
    """a bijection p with sum V1[r]*V2[p[r]] = 0: all permutations for up to 8 rows, else a random search"""
    f=len(V1)
    if f<=8:
        for p in itertools.permutations(range(f)):
            if sum(V1[r]*V2[p[r]] for r in range(f))==0: return p
        return None
    import random
    rr=random.Random(12345)
    for _ in range(60):
        p=list(range(f)); rr.shuffle(p); cur=sum(V1[r]*V2[p[r]] for r in range(f))
        for it in range(4000):
            if cur==0: return tuple(p)
            i,j=rr.randrange(f),rr.randrange(f)
            if i==j: continue
            new=cur-V1[i]*V2[p[i]]-V1[j]*V2[p[j]]+V1[i]*V2[p[j]]+V1[j]*V2[p[i]]
            if abs(new)<=abs(cur) or rr.random()<0.05: cur=new; p[i],p[j]=p[j],p[i]
        if cur==0: return tuple(p)
    return None
def build(a,b,V1,V2,q):
    A=np.array([[a[(j-i)%q] for j in range(q)] for i in range(q)]); B=np.array([[b[(j-i)%q] for j in range(q)] for i in range(q)])
    top=np.block([[A,B],[-B.T,A.T]])
    bord=np.array([[V1[r]]*q+[V2[r]]*q for r in range(len(V1))]).reshape(len(V1),2*q)
    return np.vstack([top,bord]) if len(V1) else top
def check(X,n):
    lv=sorted(range(-(n-1)//2,(n-1)//2+1)) if n%2 else sorted(range(-(n-1),n,2))
    G=X.T@X
    return all(sorted(X[:,j].tolist())==lv for j in range(X.shape[1])) and not (G-np.diag(np.diag(G))).any()
if __name__=="__main__":
    n=int(sys.argv[1]); q=int(sys.argv[2]); maxsol=int(sys.argv[3]) if len(sys.argv)>3 else 1; maxconf=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
    sols,nconf=run(n,q,maxsol,maxconf)
    if sols:
        s=sols[0]; X=build(s['a'],s['b'],s['V1'],s['V2'],q)
        np.savetxt('olh%d_%d.txt'%(n,2*q),X,fmt='%d'); json.dump(sols,open('tcb_%d_%d.json'%(n,2*q),'w'))
