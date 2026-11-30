"""Product designs.  From an orthogonal Latin hypercube L with n1 runs and k columns and an n1 x k matrix A of
+-1 with orthogonal columns, the n1*m x k array with rows (i, l) and entries  A[i][j]*beta_l + m*L[i][j]
(beta = levels of an m-run design, everything in the integer scaling 2*level) is an orthogonal Latin hypercube
with n1*m runs and k columns.  This script builds the instances used as bases and writes OLH_prod.lean."""
import json, os, numpy as np
d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'designs', 'all_designs.json')))
def levels(n): return [2*i-(n-1) for i in range(n)]
def is_olh(X):
    n,k = X.shape; lv = sorted(levels(n))
    G = X.T@X
    return all(sorted(X[:,j].tolist()) == lv for j in range(k)) and (G-np.diag(np.diag(G))==0).all()
def chi(q):
    sq = {(x*x) % q for x in range(1,q)}
    return lambda a: 0 if a % q == 0 else (1 if a % q in sq else -1)
def paley1(q):            # q = 3 mod 4 prime: Hadamard matrix of order q+1
    c = chi(q); Q = np.array([[c(j-i) for j in range(q)] for i in range(q)])
    S = np.zeros((q+1,q+1),dtype=int); S[0,1:] = 1; S[1:,0] = -1; S[1:,1:] = Q
    return S + np.eye(q+1,dtype=int)
def paley2(q):            # q = 1 mod 4 prime: Hadamard matrix of order 2(q+1)
    c = chi(q); Q = np.array([[c(j-i) for j in range(q)] for i in range(q)])
    C = np.zeros((q+1,q+1),dtype=int); C[0,1:] = 1; C[1:,0] = 1; C[1:,1:] = Q
    I = np.eye(q+1,dtype=int)
    return np.block([[C+I, C-I],[C-I, -C-I]])
def product(L, A, m):
    n1,k = L.shape; beta = levels(m)
    return np.array([[A[i][j]*beta[l] + m*L[i][j] for j in range(k)] for i in range(n1) for l in range(m)])
L24 = np.array(d['24,18']['X']); L28 = np.array(d['28,26']['X']); L16 = np.array(d['16,14']['X'])
H24 = paley1(23); H28 = paley2(13)
assert (H24.T@H24 == 24*np.eye(24)).all() and (H28.T@H28 == 28*np.eye(28)).all()
assert is_olh(L24) and is_olh(L28) and is_olh(L16)
out = {}
for (L,H,m) in [(L24,H24,2),(L24,H24,3),(L28,H28,2),(L28,H28,3),(L28,H28,5),(L28,H28,7),(L16,np.sign(L16),2),(L16,np.sign(L16),3)]:
    n1,k = L.shape; X = product(L, H[:,:k], m); assert is_olh(X), (n1,m)
    out[(n1*m,k)] = X; print('product design', X.shape, 'ok')
json.dump({f"{n},{k}": X.tolist() for (n,k),X in out.items()}, open('product_designs.json','w'))
# Lean
T = ['import OLH_many\n', '/-!\n# Product designs and sixteen columns for the multiples of 4\n\n'
     'The designs below are products of the 24-run, 18-column design and of the 28-run, 26-column design\n'
     'of `OLH_many.lean` with a Hadamard matrix and the levels of an `m`-run design (script `gen_prod.py`).\n'
     'Each is checked directly.  With the 32-run stacking step they give 16 orthogonal columns for every\n'
     'multiple of 4 from 24 on, apart from ten run sizes.\n-/\n', 'namespace OLH\n']
for (n,k),X in sorted(out.items()):
    if (n,k) in [(32,14),(48,14)]: continue
    T.append(f"def p{n} : List (List Int) := [\n" + ",\n".join("  [" + ", ".join(str(v) for v in r) + "]" for r in X.tolist()) + "]\n")
    T.append(f"theorem prod_{n}_{k}b : isOLH {n} {k} p{n} = true := by decide +kernel\n")
open('prod_body.lean','w').write("\n".join(T))
print(sorted(out.keys()))
