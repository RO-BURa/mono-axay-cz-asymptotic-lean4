# Prepared with an AI Assistant.
# Check of ThetaKeep / ThetaPairK on the fixed families (odd c): the blue share
# (1 - 1/c) * int_{2g}^1 P_-  that prop128_self used to drop, and the net gain
# (1 - 1/c) * int_{2g}^1 (1 - eta(Lam w)) P_-(w) dw  over cost_ge_odd_front (family columns exact,
# the integral on a float grid).  g is the balance point Q(2g) = g of the self class.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from pairfam_formula import family
from cont_step_exact import rsteps, family_cols
def val(st,x):
    for I,v in st:
        if I[0]<=x<I[1]: return v
    return st[-1][1]
for a0,c0 in [(41,3),(61,3),(41,5),(101,3),(101,5)]:
    prm,_=family(a0,c0); cols=family_cols(a0,c0,prm)
    a,c=F(a0),F(c0); ci=c0; lam,w=a/c,1/a
    R=[rsteps(mu,q,w,lam) for mu,q in cols]
    def Q0(x): return sum(v*(min(x,I[1])-I[0]) for I,v in R[0] if I[0]<x)
    # gamma: Q0(2g)=g, bisection
    lo,hi=F(2,5),F(1,2)
    for _ in range(60):
        mid=(lo+hi)/2
        if Q0(2*mid)>mid: lo=mid
        else: hi=mid
    g=float(lo)
    def eta(x): return sum(float(val([((s_[0],s_[1]),s_[2]) for s_ in cols[j][0]],F(x))) for j in range(1,ci))/(ci-1)
    N=4000; G=0.0; T=0.0
    for i in range(N):
        om=2*g+(1-2*g)*(i+0.5)/N
        P=2*float(Q0(F(om)))-om; Pm=max(-P,0)
        e=eta(om*float(lam))
        G+=(1-1/c0)*(1-e)*Pm*(1-2*g)/N; T+=(1-1/c0)*Pm*(1-2*g)/N
    print(a0,c0,'gamma=%.5f kept_total=%.4e gain=%.4e'%(g,T,G))
