"""End bathtub: replaces the multiples' profile of every class on the end window [lam - W, lam] by random profiles
and checks, exactly, (1) J is affine in the end profiles (midpoint test), (2) for the same red mass per class, J is
at least its value with that mass pushed to the end of the window.  Usage: end_bathtub_test.py a c W trials seed"""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import J, family_cols
from case_a_test import paint
from pairfam_formula import family
a,c=int(sys.argv[1]),int(sys.argv[2]); W=F(sys.argv[3]); trials,seed=int(sys.argv[4]),int(sys.argv[5]); random.seed(seed)
prm,r=family(a,c); lam=F(a,c)
def randend():
    n=random.randint(1,4); cuts=sorted(F(random.randint(0,1000),1000)*W for _ in range(2*n)); prof=[]
    for i in range(0,2*n,2): prof.append((lam-W+cuts[i],lam-W+cuts[i+1],F(random.choice([1,1,F(1,2)]))))
    return prof
def setend(cols,ends):
    out=[]
    for (mu,q),pr in zip(cols,ends):
        m=paint(mu,lam-W,lam,0)
        for x0,x1,v in pr:
            if x1>x0: m=paint(m,x0,x1,v)
        out.append(([s for s in m if s[1]>s[0]],q))
    return out
mass=lambda pr: sum((x1-x0)*v for x0,x1,v in pr)
worst_aff=0; worst_bath=None
for t in range(trials):
    p=[x*(1+F(random.randint(-200,200),1000)) for x in prm]; base=family_cols(a,c,p)
    E1=[randend() for _ in range(c)]; E2=[randend() for _ in range(c)]
    J1=J(a,c,setend(base,E1)); J2=J(a,c,setend(base,E2))
    Em=[[(x0,x1,v/2) for x0,x1,v in e1]+[] for e1 in E1]
    # midpoint as a profile: sum of halves (paint cannot add), so build on a common grid
    def dens(pr,x): return sum(v for x0,x1,v in pr if x0<=x<x1)
    Emid=[]
    for e1,e2 in zip(E1,E2):
        pts=sorted({lam-W,lam}|{x for s in e1+e2 for x in s[:2]}); Emid.append([(pts[i],pts[i+1],(dens(e1,(pts[i]+pts[i+1])/2)+dens(e2,(pts[i]+pts[i+1])/2))/2) for i in range(len(pts)-1)])
    Jm=J(a,c,setend(base,Emid)); worst_aff=max(worst_aff,abs(Jm-(J1+J2)/2))
    Eend=[[(lam-mass(e),lam,F(1))] for e in E1]; Je=J(a,c,setend(base,Eend))
    d=J1-Je; worst_bath=d if worst_bath is None else min(worst_bath,d)
print(a,c,'W',W,'trials',trials,'max |affine defect| =',float(worst_aff),'min J(random) - J(pushed to end) =',float(worst_bath))
