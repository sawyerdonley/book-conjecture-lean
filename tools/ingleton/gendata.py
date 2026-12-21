import pickle
from faces import *
def L(rows): return "[" + ",\n  ".join("[" + ", ".join(str(int(v)) for v in r) + "]" for r in rows) + "]"
perms_l=perms
P=[[idx(pm(p,m)) for m in range(1,16)] for p in perms_l]
FP=[]
for p in perms_l:
    row=[]
    for s in range(NF):
        # A[t][pm(m)] = A[s][m]
        tgt=[0]*15
        for m in range(1,16): tgt[idx(pm(p,m))]=forms[s][idx(m)]
        row.append(forms.index(tgt))
    FP.append(row)
RP=[raymap[p] for p in perms_l]
INV=[]
for si,p in enumerate(perms_l):
    for ti,q in enumerate(perms_l):
        if all(P[si][P[ti][i]]==i for i in range(15)): INV.append(ti); break
open('data.lean','w').write(f"""def formsL : List (List ℤ) := {L(forms)}

def raysL : List (List ℤ) := {L(R)}

def permL : List (List ℕ) := {L(P)}

def fpL : List (List ℕ) := {L(FP)}

def rpL : List (List ℕ) := {L(RP)}

def invL : List ℕ := {INV}
""")
print(len(INV), forms==[list(f) for f in forms])
