"""Potential h(xi) of one J+ class (exact first variation of J, scaled by a*c^2) on the grid 0, 0.1, ..., 2 for random perturbed
colourings; checks that h is increasing.  Usage: potential_plus_test.py a c seed trials"""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import J, family_cols
from case_a_test import paint
from pairfam_formula import family
a,c,seed,trials=map(int,sys.argv[1:5]); random.seed(seed)
prm,r=family(a,c); lam=F(a,c); eps=F(1,4000)
plus=[j for j in range(c) if (2*j)%c and 2*j<c]
def val(st,x): return [s[2] for s in st if s[0]<=x<s[1]][0]
grid=[F(k,10) for k in range(0,21)]
bad=0
for t in range(trials):
    p=[x*(1+F(random.randint(-150,150),1000)) for x in prm]
    cols=family_cols(a,c,p)
    for _ in range(random.choice([0,1,2,3])):
        j=random.randrange(c); w=F(random.randint(1,150),1000)
        x0=F(random.randint(0,int(2.2*1000)),1000); v=random.choice([0,1,F(1,2)])
        if random.random()<.6: cols[j]=(paint(cols[j][0],x0,min(lam,x0+w),v),cols[j][1])
        else: cols[j]=(cols[j][0],paint(cols[j][1],x0,min(lam,x0+w),v))
    J0=J(a,c,cols); j=random.choice(plus); mu,q=cols[j]; hs=[]
    for xi in grid:
        v=val(mu,xi+eps/2); d=F(1,2) if v<=F(1,2) else F(-1,2)
        c2=list(cols); c2[j]=(paint(mu,xi,xi+eps,v+d),q)
        hs.append((J(a,c,c2)-J0)/(d*eps)*a*c*c)
    diffs=[float(y-x) for x,y in zip(hs,hs[1:])]
    m=min(diffs)
    if m<0: bad+=1; print('NONMONO trial',t,'min step',m,[round(float(h),3) for h in hs],flush=True)
    else: print('ok',t,'min step',round(m,5),'h(0)',round(float(hs[0]),3),'h(2)',round(float(hs[-1]),3),flush=True)
print(a,c,'nonmonotone',bad,'of',trials)
