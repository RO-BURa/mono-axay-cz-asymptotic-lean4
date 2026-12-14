"""(S2) broken on purpose: the self classes' other numbers are made blue on [0, l], l <= W/lam, so the
average red density rho is below 1/2 at the z positions of the J+ start window.  Then, exactly in rationals:
 (1) the start bathtub: min over random J+ start profiles of J(random) - J(pushed to front), compared with
     the Lean bound -D^2/a_net (AxayBath.start_bathtub_loss), D = m l/(c a), a_net = (m/(a c^2))(m/c - (2m+1)/a);
 (2) the self cost of the blue piece, J(broken, front) - J(family, front).
Usage: s2_break_test.py a c W l_frac trials seed   (l = l_frac * W / lam)
Prepared with an AI Assistant."""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as F
from cont_step_exact import J, family_cols
from case_a_test import paint
from pairfam_formula import family
a,c=int(sys.argv[1]),int(sys.argv[2]); W=F(sys.argv[3]); lf=F(sys.argv[4]); trials,seed=int(sys.argv[5]),int(sys.argv[6])
random.seed(seed)
prm,r=family(a,c); lam=F(a,c); ell=lf*W/lam
ns=2 if c%2==0 else 1; m=(c-ns)//2
plus=[j for j in range(c) if 0<2*j<c]; selfs=[j for j in range(c) if (2*j)%c==0]
def randstart():
    n=random.randint(1,4); cuts=sorted(F(random.randint(0,1000),1000)*W for _ in range(2*n)); prof=[]
    for i in range(0,2*n,2): prof.append((cuts[i],cuts[i+1],F(random.choice([1,1,F(1,2)]))))
    return prof
def setstart(cols,starts):
    out=[]
    for j,(mu,q) in enumerate(cols):
        if j in starts:
            mm=paint(mu,F(0),W,0)
            for x0,x1,v in starts[j]:
                if x1>x0: mm=paint(mm,x0,x1,v)
            mu=[s for s in mm if s[1]>s[0]]
        out.append((mu,q))
    return out
def breakself(cols):
    out=[]
    for j,(mu,q) in enumerate(cols):
        if j in selfs and ell>0: q=[s for s in paint(q,F(0),ell,0) if s[1]>s[0]]
        out.append((mu,q))
    return out
mass=lambda pr: sum((x1-x0)*v for x0,x1,v in pr)
D=F(m)*ell/(c*a); anet=F(m,a*c*c)*(F(m,c)-F(2*m+1,a))
bound=-(D*D/anet) if anet>0 else None
worst=None; cost=None
for t in range(trials):
    p=[x*(1+F(random.randint(-200,200),1000)) for x in prm]
    fam=family_cols(a,c,p); base=breakself(fam)
    S=[{j:randstart() for j in plus}]
    for S1 in S:
        J1=J(a,c,setstart(base,S1))
        Sf={j:[(F(0),mass(S1[j]),F(1))] for j in plus}
        Jf=J(a,c,setstart(base,Sf)); Jf0=J(a,c,setstart(fam,Sf))
        d=J1-Jf; worst=d if worst is None else min(worst,d)
        cc=Jf-Jf0; cost=cc if cost is None else min(cost,cc)
print(a,c,'W',W,'l',float(ell),'trials',trials,
      '| min J(rand)-J(front) =',float(worst),'| Lean loss bound -D^2/a_net =',(float(bound) if bound is not None else None),
      '| min self cost of blue piece =',float(cost))
