import pickle
from itertools import combinations
from cone import idx,sname
forms,fnames,R=pickle.load(open('cone.pkl','rb'))
cls=pickle.load(open('raycls.pkl','rb'))
L=lambda xs:"["+", ".join(f"({m}, {c})" for m,c in xs)+"]"
ir=[]
for k in range(34):
    spec=[(i+1,forms[k][i]) for i in range(15) if forms[k][i]!=0]
    head=f"  · rw [form_spec {k} {L(spec)} (by decide)]; simp only [specVal, ext_vecOf g hg.normalized]; push_cast"
    if k<4:
        p=15-(1<<k)
        ir.append(head+f"\n    have := hg.monotone (show maskSet {p} ⊆ maskSet 15 by decide); linarith")
    elif k<28:
        pos=[m for m,c in spec if c>0]; neg=[m for m,c in spec if c<0]
        # elemental: g(iK)+g(jK)-g(ijK)-g(K); K may be 0 (absent from spec)
        p,q=pos; u=max(neg) if neg else None
        w=p&q; u=p|q
        ir.append(head+f"\n    have := hg.submodular (maskSet {p}) (maskSet {q})\n    rw [show maskSet {p} ∪ maskSet {q} = maskSet {u} by decide, show maskSet {p} ∩ maskSet {q} = maskSet {w} by decide] at this\n    {'rw [maskSet_zero, hg.normalized] at this; ' if w==0 else ''}linarith")
    else:
        i=k-28
        ir.append(head+f"\n    have := hI{i+1}\n    simp only [ingleton, I, cmi, sa, sb, sc, sd, s0, ← maskSet_or] at this\n    norm_num at this\n    rw [maskSet_zero, hg.normalized] at this; linarith")
names={'a':'a','b':'b','c':'c','d':'d'}
book={('c',1):'book_rho_c1',('d',1):'book_rho_d1',('cd',1):'book_rho_cd1 n',('acd',2):'book_rho_acd2 n',('bcd',2):'book_rho_bcd2 n',('abcd',3):'book_rho_abcd3 n'}
arr={0:('2','lineUZ','lineUZ','lineMZ'),2:('2','lineU2Z','lineU2Z','lineM2Z'),1:('1','zeroZ','zeroZ','m0Z')}
rb=[]
for j,kind,info in cls:
    if kind=='S':
        rb.append(f"lemma ray_book_{j} : HasSymmetricBook n (rayRank {j}) :=\n  saturatedSpine_hasSymmetricBook n _ (rayRank_isPolymatroid {j} (by decide) (by decide))\n    (rayRank_saturated {j} (by decide))")
    elif kind=='P':
        P,r=info; Ps=sname(P); setl="{"+",".join(Ps)+"}"
        rb.append(f"lemma ray_book_{j} : HasSymmetricBook n (rayRank {j}) :=\n  hsb_congr (rayRank_rhoR {j} {setl} {r} (by decide)) ({book[(Ps,r)]})")
    else:
        q,u1,u2,mu=arr[j]
        rb.append(f"lemma ray_book_{j} : HasSymmetricBook n (rayRank {j}) :=\n  hasSymmetricBook_of_counts (q := {q}) (cond_{j} n) _\n    (rayRank_table {j} {q} {u1} {u2} {mu} (by decide))")
allb="lemma ray_books : ∀ j < 35, HasSymmetricBook n (rayRank j) := by\n  intro j hj\n  rcases lt35_cases j hj with "+"|".join(["rfl"]*35)+"\n"+"\n".join(f"  · exact ray_book_{j}" for j in range(35))
open('ir.lean','w').write("\n".join(ir))
open('rb.lean','w').write("\n\n".join(rb)+"\n\n"+allb)
