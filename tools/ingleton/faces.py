import pickle
from itertools import permutations
from cone import forms,fnames,dot,rank,idx,sname
forms,fnames,R=pickle.load(open('cone.pkl','rb'))
R=[tuple(r) for r in R]; NR=len(R); NF=len(forms)
FV=[[dot(f,r) for r in R] for f in forms]   # FV[k][j]
zr=[frozenset(j for j in range(NR) if FV[k][j]==0) for k in range(NF)]  # rays on facet k
def rays_of(S):
    s=frozenset(range(NR))
    for k in S: s&=zr[k]
    return s
def closure_rays(rs): return frozenset(k for k in range(NF) if all(FV[k][j]==0 for j in rs))
# S4 action on masks, rays, forms
def pm(p,m): return sum(1<<p[i] for i in range(4) if m>>i&1)
perms=list(permutations(range(4)))
def permvec(p,v):  # (relabel by p): w[m] = v[pm(p,m)]
    return tuple(v[idx(pm(p,m))] for m in range(1,16))
rayidx={r:j for j,r in enumerate(R)}
raymap={p:[rayidx[permvec(p,r)] for r in R] for p in perms}
assert all(None not in v for v in raymap.values())
def canon(rs):
    return min(tuple(sorted(raymap[p][j] for j in rs)) for p in perms)
dimc={}
def dim(rs):
    if rs not in dimc: dimc[rs]=rank([R[j] for j in rs]) if rs else 0
    return dimc[rs]
def facets(rs):
    d=dim(rs); Z=closure_rays(rs); out=set()
    for k in range(NF):
        if k in Z: continue
        sub=rs&zr[k]
        if dim(sub)==d-1: out.add(sub)
    return out
# enumerate all faces up to symmetry by BFS from full
full=frozenset(range(NR))
seen={canon(full):full}; stack=[full]
while stack:
    F=stack.pop()
    for G in facets(F):
        c=canon(G)
        if c not in seen: seen[c]=G; stack.append(G)
print('faces up to S4:',len(seen))
from collections import Counter
print(Counter(dim(F) for F in seen.values()))
pickle.dump((R,FV,zr,raymap,perms),open('faces.pkl','wb'))
