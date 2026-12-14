"""Test: replacing the J+ multiples on [0, 2] by the threshold 1_[0, m] with the same mass m never raises J
(exact evaluation, random near-optimal colourings).  Usage: rearrange_plus_test.py a c seed trials"""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import ratio, family_cols
from case_a_test import paint
from pairfam_formula import family
def mass(st,x0,x1): return sum(v*max(F(0),min(b,x1)-max(a,x0)) for a,b,v in st)
def rearr(st,L,lam):
    m=mass(st,F(0),L)
    new=[s for s in paint(st,F(0),L,0)]
    return paint(new,F(0),m,1) if m>0 else new
random.seed(int(sys.argv[3]))
a,c=int(sys.argv[1]),int(sys.argv[2])
prm,r=family(a,c); lam=F(a,c); base=family_cols(a,c,prm)
B0,A0,T0,A1,T1,T2=prm
keys=[B0,A0,A1,F(1),F(1,2),2*B0]
plus=[j for j in range(c) if (2*j)%c and 2*j<c]
worst=None
for t in range(int(sys.argv[4])):
    cols=[(list(m),list(q)) for m,q in base]
    for _ in range(random.choice([1,2,3,4])):
        j=random.randrange(c); which=random.randrange(2)
        eps=F(random.randint(1,80),10000)
        x0=max(F(0),min(lam-eps,random.choice(keys)+F(random.randint(-80,80),10000)))
        v=random.choice([0,1,F(1,2),F(1,4),F(3,4)])
        if which==0: cols[j]=(paint(cols[j][0],x0,x0+eps,v),cols[j][1])
        else: cols[j]=(cols[j][0],paint(cols[j][1],x0,x0+eps,v))
    r1=ratio(a,c,cols)
    cols2=[(rearr(m,F(2),lam),q) if j in plus else (m,q) for j,(m,q) in enumerate(cols)]
    r2=ratio(a,c,cols2)
    d=float(r1-r2)
    if worst is None or d<worst: worst=d
    if d<0: print('rearrangement increased J by',-d,flush=True)
print(a,c,'min of J(orig)-J(rearranged) =',worst)
