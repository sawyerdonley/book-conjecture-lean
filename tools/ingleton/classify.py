import pickle
from itertools import combinations
from cone import idx,sname
forms,fnames,R=pickle.load(open('cone.pkl','rb'))
def rho(P,r): return tuple(min(r,bin(m&P).count('1')) for m in range(1,16))
known={}
for P in range(1,16):
    for r in range(1,4):
        if r<=bin(P).count('1'): known[rho(P,r)]=f"rho_{sname(P)},{r}"
def pm(p,m): return sum(1<<p[i] for i in range(4) if m>>i&1)
def pv(p,v): return tuple(v[idx(pm(p,m))] for m in range(1,16))
G=[(0,1,2,3),(1,0,2,3),(0,1,3,2),(1,0,3,2)]
seen=set()
for j,r in enumerate(R):
    r=tuple(r)
    orb=sorted(set(pv(p,r) for p in G))
    key=orb[0]
    tag=known.get(r,'')
    if key in seen: continue
    seen.add(key)
    print(j, tag or 'OTHER', {sname(m):r[idx(m)] for m in range(1,16)}, 'orbit',len(orb), [known.get(o,'?') for o in orb])
