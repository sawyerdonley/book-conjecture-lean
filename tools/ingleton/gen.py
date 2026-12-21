import pickle,sys
sys.setrecursionlimit(10000)
from faces import *
from lp import feasible, Fr
from math import lcm
from gendata import P,FP,RP,INV
memo={}
def visit(c):
    if c in memo: return
    memo[c]=None
    F=frozenset(c)
    if not F: return
    fs=facets(F); best=None
    for r in sorted(F):
        ch=[G for G in fs if r not in G]
        cc=len(set(canon(G) for G in ch if canon(G) not in memo))
        key=(cc,len(ch))
        if best is None or key<best[0]: best=(key,r,ch)
    memo[c]=(best[1],best[2])
    for G in best[2]: visit(canon(G))
visit(canon(full))
print('faces',len(memo))
Zof={c:sorted(closure_rays(frozenset(c))) for c in memo}
def AR(k,j): return FV[k][j]
cache={}
def cert(t,S):
    S=tuple(sorted(set(S)))
    key=(t,S)
    if key in cache: return cache[key]
    if t in S: res=(1,[],[(t,1)])
    else:
        cols=[forms[h] for h in range(NF)]+[[-x for x in forms[s]] for s in S]+[forms[s] for s in S]
        M=[[col[i] for col in cols] for i in range(15)]
        z=feasible(M,[-x for x in forms[t]])
        assert z is not None,(t,S)
        D=1
        for v in z: D=lcm(D,v.denominator)
        nu=[(h,int(z[h]*D)) for h in range(NF) if z[h]!=0]
        ns=len(S)
        mu=[(s,int((z[NF+i]-z[NF+ns+i])*D)) for i,s in enumerate(S) if z[NF+i]-z[NF+ns+i]!=0]
        res=(D,nu,mu)
    cf,nu,mu=res
    for i in range(15):
        assert cf*forms[t][i]+sum(c*forms[h][i] for h,c in nu)==sum(c*forms[s][i] for s,c in mu)
    cache[key]=res; return res
def mingen(c):
    F=frozenset(c); Z=list(Zof[c])
    for s in sorted(Z, key=lambda s:-sum(1 for v in forms[s] if v)):
        Z2=[x for x in Z if x!=s]
        if rays_of(Z2)==F: Z=Z2
    return sorted(Z)
Zof={c:mingen(c) for c in memo}
ID=perms.index((0,1,2,3))
order=sorted(memo,key=lambda c:len(c) and dim(frozenset(c)))
name={c:f"face{i}" for i,c in enumerate(order)}
def Ll(xs): return "["+", ".join(str(x) for x in xs)+"]"
def Lc(cs): return "["+", ".join(f"({a}, {b})" for a,b in cs)+"]"
out=[]
ncert=0
for c in order:
    Z=Zof[c]; nm=name[c]
    if not c:
        # zero face: coordinate certificates
        cs=[]
        for e in range(15):
            cols=[forms[h] for h in range(NF)]+[[-x for x in forms[h]] for h in range(NF)]
            M=[[col[i] for col in cols] for i in range(15)]
            z=feasible(M,[int(i==e) for i in range(15)])
            D=1
            for v in z: D=lcm(D,v.denominator)
            assert D==1
            L=[(h,int(z[h]-z[NF+h])) for h in range(NF) if z[h]-z[NF+h]!=0]
            cs.append(f"({e}, {Lc(L)})")
        zc=[]
        for t in range(NF):
            if t in Z: continue
            cf,nu,mu=cert(t,Z); zc.append(f"({t}, ({cf}, {Lc(nu)}, {Lc(mu)}))")
        out.append(f"""theorem {nm} : ∀ x : V, IR x → (∀ s ∈ ({Ll(Z)} : List ℕ), form s x = 0) → GenV x :=
  fun x hx hz => face_zero_of [{", ".join(cs)}] (by decide) x
    (all_zero_of {Ll(Z)} [{", ".join(zc)}] (by decide) x hx hz)
""")
        continue
    r,ch=memo[c]
    F=frozenset(c)
    k0=next(k for k in range(NF) if AR(k,r)>0)
    cases=[]
    for k in range(NF):
        if AR(k,r)<=0: cases.append("    · exact absurd hkpos (by decide)"); continue
        G=F&zr[k]
        cand=[phi for phi in ch if G<=phi]
        phi=next((p for p in cand if p==G),cand[0])
        cp=canon(phi)
        tau=next(i for i,p in enumerate(perms) if tuple(sorted(raymap[p][j] for j in phi))==cp)
        S=[k]+Z
        Zc=Zof[cp]
        certs=[]
        for s in Zc:
            t=FP[tau][s]
            if t in S: continue
            cf,nu,mu=cert(t,S); ncert+=1
            certs.append(f"({s}, ({cf}, {Lc(nu)}, {Lc(mu)}))")
        cases.append(f"    · exact edge {tau} {Ll(S)} {Ll(Zc)} [{', '.join(certs)}] (by decide) {name[cp]} y hy hS")
    out.append(f"""theorem {nm} : ∀ x : V, IR x → (∀ s ∈ ({Ll(Z)} : List ℕ), form s x = 0) → GenV x :=
  peel_face {Ll(Z)} {r} (by norm_num) (by decide) ⟨{k0}, by norm_num, by decide⟩ (by
    intro k hk hkpos y hy hzy hky
    have hS : ∀ s ∈ k :: ({Ll(Z)} : List ℕ), form s y = 0 := List.forall_mem_cons.mpr ⟨hky, hzy⟩
    rcases lt34_cases k hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
{chr(10).join(cases)})
""")
root=name[canon(full)]
out.append(f"""theorem cone_theorem (x : V) (hx : IR x) : GenV x := {root} x hx (by simp)
""")
open('faces.lean','w').write("\n".join(out))
print('certs',ncert,'lp',len(cache), 'root',root, 'Zroot',Zof[canon(full)])
