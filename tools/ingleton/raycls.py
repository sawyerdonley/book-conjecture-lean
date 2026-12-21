import pickle
from cone import idx,sname
forms,fnames,R=pickle.load(open('cone.pkl','rb'))
def rho(P,r): return tuple(min(r,bin(m&P).count('1')) for m in range(1,16))
known={}
for P in range(1,16):
    for r in range(1,4):
        if r<=bin(P).count('1'): known.setdefault(rho(P,r),(P,r))
cls=[]
for j,r in enumerate(R):
    r=tuple(r)
    sat = r[idx(3)]==r[idx(15)]
    if sat: cls.append((j,'S',None))
    elif r in known: cls.append((j,'P',known[r]))
    else: cls.append((j,'C',{sname(m):r[idx(m)] for m in range(1,16)}))
for x in cls:
    if x[1]!='S': print(x[0],x[1],x[2] if x[1]=='C' else (sname(x[2][0]),x[2][1]))
print('sat',sum(1 for x in cls if x[1]=='S'))
pickle.dump(cls,open('raycls.pkl','wb'))
