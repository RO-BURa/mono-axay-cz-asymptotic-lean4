"""Theta-version of 10.6' and (H1): on jittered case-A families, exact values (Fractions) of
BB - RR at sample points x of the window [2 lam gamma, lam], split into the self share (self classes only)
and the total (all classes, pairs j with -j).  Both must be >= 0 for (H1).
Usage: h1_theta_window_check.py a c trials seed npts [jit_per_mille] [B0_low_per_mille]   Prepared with an AI Assistant."""
import sys, random; sys.path.insert(0, __import__('os').path.dirname(__file__))
from fractions import Fraction as F
from cont_step_exact import rsteps, family_cols
from pairfam_formula import family
a0,c0,K,seed,npts=map(int,sys.argv[1:6]); JIT=int(sys.argv[6]) if len(sys.argv)>6 else 200; B0LO=int(sys.argv[7]) if len(sys.argv)>7 else -6
rng=random.Random(seed); prm0,_=family(a0,c0)
a,c=F(a0),F(c0); lam,w=a/c,1/a; neg=[(-j)%c0 for j in range(c0)]; Sc=[j for j in range(c0) if neg[j]==j]
def conv(D,j,k,x):
    t=F(0)
    for I,v1 in D[j]:
        if v1==0: continue
        for K_,v2 in D[k]:
            if v2==0: continue
            L=min(I[1],x-K_[0])-max(I[0],x-K_[1])
            if L>0: t+=v1*v2*L
    return t
mins=[None,None]
for t in range(K):
    prm=[x*(1+F(rng.randint(-JIT,JIT),1000)) for x in prm0] if t else list(prm0)
    if t: prm[0]=prm0[0]*(1+F(rng.randint(B0LO,2),1000))
    cols=family_cols(a0,c0,prm); R=[rsteps(mu,q,w,lam) for mu,q in cols]; B=[[(I,1-v) for I,v in r] for r in R]
    B0,A0=prm[0],prm[1]; g=B0-(B0-A0)/a
    lo=2*lam*g; ms=None; mt=None
    for i in range(npts):
        x=lo+(lam-lo)*F(2*i+1,2*npts)
        ds=sum(conv(B,j,j,x)-conv(R,j,j,x) for j in Sc)/c
        dt=sum(conv(B,j,neg[j],x)-conv(R,j,neg[j],x) for j in range(c0))/c
        ms=ds if ms is None else min(ms,ds); mt=dt if mt is None else min(mt,dt)
    print(f"trial {t}: gamma={float(g):.4f} window [{float(lo):.3f},{float(lam):.3f}]  min self BB-RR={float(ms):.4e}  min total={float(mt):.4e}",flush=True)
    for k,v in ((0,ms),(1,mt)): mins[k]=v if mins[k] is None else min(mins[k],v)
print(f"(a,c)=({a0},{c0}): min self {float(mins[0]):.4e}, min total {float(mins[1]):.4e}")
