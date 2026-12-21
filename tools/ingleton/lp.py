from fractions import Fraction as Fr
from math import lcm
def feasible(M, b):
    """find z>=0 with M z = b (exact, Bland). returns list or None"""
    m=len(M); n=len(M[0])
    T=[]
    for i in range(m):
        row=[Fr(x) for x in M[i]]; bi=Fr(b[i])
        if bi<0: row=[-x for x in row]; bi=-bi
        T.append(row+[Fr(int(i==j)) for j in range(m)]+[bi])
    basis=[n+i for i in range(m)]
    N=n+m
    # phase1 objective: minimize sum artificials -> reduced costs
    def obj():
        c=[Fr(0)]*(N+1)
        for i in range(m):
            for j in range(N+1): c[j]-=T[i][j]
        for i in range(m): c[n+i]+=0
        for j in range(n,N): c[j]+=1  # cost 1 on artificials
        return c
    c=obj()
    # recompute properly: reduced cost r_j = cost_j - sum_i cost_basis_i * T[i][j]
    cost=[Fr(0)]*n+[Fr(1)]*m
    while True:
        cb=[cost[bv] for bv in basis]
        red=[cost[j]-sum(cb[i]*T[i][j] for i in range(m)) for j in range(N)]
        ent=next((j for j in range(N) if red[j]<0),None)
        if ent is None: break
        ratios=[(T[i][-1]/T[i][ent],basis[i],i) for i in range(m) if T[i][ent]>0]
        if not ratios: return None
        _,_,r=min(ratios)
        pv=T[r][ent]; T[r]=[x/pv for x in T[r]]
        for i in range(m):
            if i!=r and T[i][ent]!=0:
                f=T[i][ent]; T[i]=[x-f*y for x,y in zip(T[i],T[r])]
        basis[r]=ent
    z=[Fr(0)]*N
    for i,bv in enumerate(basis): z[bv]=T[i][-1]
    if any(z[j]!=0 for j in range(n,N)): return None
    return z[:n]
