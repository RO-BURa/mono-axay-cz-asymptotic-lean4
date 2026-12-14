"""Exact check of the identity BB - RR = x - 2 Qbar(x) for 0 <= x <= lam (Qbar(x) = average over classes of the red
mass of r_j on [0, x]), class by class (self: x - 2Q_j, pair: x - Q_j - Q_-j), on jittered families.
Usage: bb_rr_identity_check.py a c trials seed npts   Prepared with an AI Assistant."""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import rsteps, family_cols
from pairfam_formula import family
a0,c0,K,seed,npts=map(int,sys.argv[1:6]); rng=random.Random(seed); prm0,_=family(a0,c0)
a,c=F(a0),F(c0); lam,w=a/c,1/a; neg=[(-j)%c0 for j in range(c0)]
def conv(D,j,k,x):
    t=F(0)
    for I,v1 in D[j]:
        for K_,v2 in D[k]:
            L=min(I[1],x-K_[0])-max(I[0],x-K_[1])
            if L>0: t+=v1*v2*L
    return t
def Q(D,j,x): return sum(v*max(F(0),min(I[1],x)-I[0]) for I,v in D[j])
bad=0; n=0
for t in range(K):
    prm=[x*(1+F(rng.randint(-500,500),1000)) for x in prm0]
    cols=family_cols(a0,c0,prm); R=[rsteps(mu,q,w,lam) for mu,q in cols]; B=[[(I,1-v) for I,v in r] for r in R]
    for i in range(npts):
        x=lam*F(rng.randint(1,10**6),10**6)
        for j in range(c0):
            d=conv(B,j,neg[j],x)-conv(R,j,neg[j],x)-(x-Q(R,j,x)-Q(R,neg[j],x)); n+=1
            if d!=0: bad+=1
print(f"(a,c)=({a0},{c0}): {n} exact comparisons, {bad} nonzero differences")
