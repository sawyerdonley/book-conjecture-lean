from fractions import Fraction as Fr
from itertools import combinations, permutations
from math import gcd
N=4; FULL=15; D=15
def idx(m): return m-1
names='abcd'
def sname(m): return ''.join(names[i] for i in range(4) if m>>i&1) or '0'
def vec(): return [0]*D
def addc(v,m,c):
    if m: v[idx(m)]+=c
forms=[]; fnames=[]
for i in range(4):
    v=vec(); addc(v,FULL,1); addc(v,FULL^(1<<i),-1); forms.append(v); fnames.append(f"top_{names[i]}")
rest=lambda i,j:[K for K in range(16) if K&((1<<i)|(1<<j))==0]
for i,j in combinations(range(4),2):
    for K in rest(i,j):
        v=vec(); addc(v,K|1<<i,1); addc(v,K|1<<j,1); addc(v,K|1<<i|1<<j,-1); addc(v,K,-1)
        forms.append(v); fnames.append(f"I_{names[i]}{names[j]}|{sname(K)}")
def Iv(i,j,K):
    v=vec(); addc(v,K|1<<i,1); addc(v,K|1<<j,1); addc(v,K|1<<i|1<<j,-1); addc(v,K,-1); return v
for i,j in combinations(range(4),2):
    z,w=[k for k in range(4) if k not in(i,j)]
    v=[-p+q+r+s for p,q,r,s in zip(Iv(i,j,0),Iv(i,j,1<<z),Iv(i,j,1<<w),Iv(z,w,0))]
    forms.append(v); fnames.append(f"Ing_{names[i]}{names[j]}")
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def rank(rows):
    M=[[Fr(x) for x in r] for r in rows]; rk=0; cols=len(M[0]) if M else 0
    for c in range(cols):
        p=next((r for r in range(rk,len(M)) if M[r][c]!=0),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for r in range(len(M)):
            if r!=rk and M[r][c]!=0:
                f=M[r][c]/M[rk][c]; M[r]=[x-f*y for x,y in zip(M[r],M[rk])]
        rk+=1
    return rk
def prim(v):
    g=0
    for x in v: g=gcd(g,abs(int(x)))
    return tuple(int(x)//g for x in v) if g else tuple(v)
def dd(A):
    # pick independent rows
    order=[];
    for k in range(len(A)):
        if rank([A[i] for i in order+[k]])==len(order)+1: order.append(k)
        if len(order)==D: break
    # inverse
    M=[[Fr(x) for x in A[k]]+[Fr(int(i==j)) for j in range(D)] for i,k in enumerate(order)]
    for c in range(D):
        p=next(r for r in range(c,D) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        pv=M[c][c]; M[c]=[x/pv for x in M[c]]
        for r in range(D):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    inv=[row[D:] for row in M]  # inv = A_sub^{-1}
    rays=[]
    for j in range(D):
        col=[inv[i][j] for i in range(D)]
        den=1
        for x in col: den=den*x.denominator//gcd(den,x.denominator)
        rays.append(prim([x*den for x in col]))
    done=list(order)
    for k in range(len(A)):
        if k in done: continue
        a=A[k]
        P=[r for r in rays if dot(a,r)>0]; Z0=[r for r in rays if dot(a,r)==0]; Ng=[r for r in rays if dot(a,r)<0]
        zs={r:frozenset(i for i in done if dot(A[i],r)==0) for r in rays}
        new=P+Z0
        for p in P:
            for q in Ng:
                common=zs[p]&zs[q]
                if len(common)<D-2: continue
                if any(common<=zs[s] for s in rays if s!=p and s!=q): continue
                ap,aq=dot(a,p),dot(a,q)
                new.append(prim([ap*y-aq*x for x,y in zip(p,q)]))
        rays=list(dict.fromkeys(new)); done.append(k)
    return rays
if __name__=='__main__':
    import pickle
    G=dd(forms[:28]); print('polymatroid rays',len(G))
    R=dd(forms); print('Ingleton rays',len(R))
    pickle.dump((forms,fnames,R),open('cone.pkl','wb'))
    for r in R:
        print({sname(m):r[idx(m)] for m in range(1,16) if True}.values().__len__(), [r[idx(m)] for m in range(1,16)])
