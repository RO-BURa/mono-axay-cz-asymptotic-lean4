"""Start bathtub for the pair classes J+ (the classes j with 0 < 2j < c, whose other numbers are red):
replaces the multiples' profile of every J+ class on the start window [0, W] by random profiles and checks, exactly,
(1) J is affine in those profiles while nothing else moves (midpoint test) and
(2) for the same red mass per class, J is at least its value with that mass pushed to the front [0, M].
Parameters of the family are jittered by up to 20% in each trial.  Usage: start_bathtub_pair_test.py a c W trials seed"""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import J, family_cols
from case_a_test import paint
from pairfam_formula import family
a,c=int(sys.argv[1]),int(sys.argv[2]); W=F(sys.argv[3]); trials,seed=int(sys.argv[4]),int(sys.argv[5]); random.seed(seed)
prm,r=family(a,c); lam=F(a,c)
plus=[j for j in range(c) if 0<2*j<c]
def randstart():
    n=random.randint(1,4); cuts=sorted(F(random.randint(0,1000),1000)*W for _ in range(2*n)); prof=[]
    for i in range(0,2*n,2): prof.append((cuts[i],cuts[i+1],F(random.choice([1,1,F(1,2)]))))
    return prof
def setstart(cols,starts):
    out=[]
    for j,(mu,q) in enumerate(cols):
        if j in starts:
            m=paint(mu,F(0),W,0)
            for x0,x1,v in starts[j]:
                if x1>x0: m=paint(m,x0,x1,v)
            mu=[s for s in m if s[1]>s[0]]
        out.append((mu,q))
    return out
mass=lambda pr: sum((x1-x0)*v for x0,x1,v in pr)
def dens(pr,x): return sum(v for x0,x1,v in pr if x0<=x<x1)
worst_aff=0; worst_bath=None
for t in range(trials):
    p=[x*(1+F(random.randint(-200,200),1000)) for x in prm]; base=family_cols(a,c,p)
    S1={j:randstart() for j in plus}; S2={j:randstart() for j in plus}
    J1=J(a,c,setstart(base,S1)); J2=J(a,c,setstart(base,S2))
    Sm={}
    for j in plus:
        e1,e2=S1[j],S2[j]; pts=sorted({F(0),W}|{x for s in e1+e2 for x in s[:2]})
        Sm[j]=[(pts[i],pts[i+1],(dens(e1,(pts[i]+pts[i+1])/2)+dens(e2,(pts[i]+pts[i+1])/2))/2) for i in range(len(pts)-1)]
    Jm=J(a,c,setstart(base,Sm)); worst_aff=max(worst_aff,abs(Jm-(J1+J2)/2))
    Sf={j:[(F(0),mass(S1[j]),F(1))] for j in plus}; Jf=J(a,c,setstart(base,Sf))
    d=J1-Jf; worst_bath=d if worst_bath is None else min(worst_bath,d)
print(a,c,'W',W,'trials',trials,'max |affine defect| =',float(worst_aff),'min J(random) - J(pushed to front) =',float(worst_bath))
